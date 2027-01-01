import { readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import assert from 'node:assert/strict';
import { renderToStaticMarkup } from 'react-dom/server';
import { IntlProvider } from 'react-intl';
import WalkLeg from '../digitransit-ui/src/client/component/itinerary/WalkLeg';
import IndoorSteps from '../digitransit-ui/src/client/component/itinerary/IndoorSteps';
import {
  getIndoorLegType,
  getIndoorStepsWithVerticalTransportation,
} from '../digitransit-ui/src/client/utils/indoorUtils';
import english from '../digitransit-ui/src/client/translations/en';
import finnish from '../digitransit-ui/src/client/translations/fi';
import swedish from '../digitransit-ui/src/client/translations/sv';

const languages = { ...english, ...finnish, ...swedish };
const [dir, out] = process.argv.slice(2);
assert(dir && out, 'Expected an HTTP directory and a new output file');
const read = (x) => JSON.parse(readFileSync(x, 'utf8'));
const neverCalled = () => {
  throw Error('No browser events during rendering');
};

function show(locale, legs, index) {
  const previousLeg = legs[index - 1],
    leg = legs[index],
    nextLeg = legs[index + 1];
  const steps = getIndoorStepsWithVerticalTransportation(
    previousLeg,
    leg,
    nextLeg,
  );
  const kind = getIndoorLegType(previousLeg, leg, nextLeg);
  const html = (body) =>
    renderToStaticMarkup(
      <IntlProvider
        locale={locale}
        messages={languages[locale]}
        onError={(e) => {
          throw e;
        }}
      >
        {body}
      </IntlProvider>,
    );
  const defaultHtml = html(
    <WalkLeg
      focusAction={neverCalled}
      focusToLeg={neverCalled}
      focusToPoint={neverCalled}
      index={index}
      leg={leg}
      previousLeg={previousLeg}
      nextLeg={nextLeg}
    />,
  );
  const listHtml = html(
    <IndoorSteps
      steps={steps}
      indoorLegType={kind}
      focusToPoint={neverCalled}
    />,
  );
  const extract = (value) =>
    [
      ...value.matchAll(
        /<div class="itinerary-intermediate-indoor-step-info">([^<]*)<\/div>/g,
      ),
    ].map((m) => m[1]);
  const list = extract(listHtml);
  assert.equal(list.length, steps.length);
  assert.equal(
    (listHtml.match(/#icon_elevator"/g) || []).length,
    steps.filter((s) => s.feature.__typename === 'ElevatorUse').length,
  );
  assert.deepEqual(extract(defaultHtml), steps.length === 1 ? list : []);
  assert.equal(defaultHtml.includes('aria-expanded="false"'), steps.length > 1);
  assert(!defaultHtml.includes('ElevatorBoardEdge'));
  assert(!listHtml.includes('ElevatorBoardEdge'));
  return {
    stepTypes: steps.map((x) => x.feature.__typename),
    kind,
    defaultText: extract(defaultHtml),
    count: steps.length,
    collapsed: steps.length > 1,
    list,
  };
}

const output = { captures: {}, controls: {} };
for (const filename of readdirSync(dir)
  .filter((s) => s.endsWith('.json'))
  .sort()) {
  const data = read(join(dir, filename)).data.planConnection;
  assert.deepEqual(data.routingErrors, []);
  const transit = data.edges.filter((e) =>
    e.node.legs.some((leg) => leg.mode === 'SUBWAY'),
  );
  assert(transit.length >= 1 && transit.length <= 3);
  const records = [];
  for (const { node } of transit) {
    const { legs } = node;
    assert.deepEqual(
      legs.map((x) => x.mode),
      ['WALK', 'SUBWAY', 'WALK'],
    );
    for (const i of [0, 2]) {
      const record = { trip: legs[1].trip.gtfsId, index: i };
      for (const locale of ['en', 'fi', 'sv'])
        record[locale] = show(locale, legs, i);
      records.push(record);
    }
  }
  for (const { node } of data.edges) {
    if (node.legs.length === 1 && node.legs[0].mode === 'WALK') {
      for (const locale of ['en', 'fi', 'sv']) {
        assert.equal(show(locale, node.legs, 0).count, 0);
      }
    }
  }
  output.captures[filename] = records;
  if (filename !== 'explicit-patched-access-chair.json') continue;
  const { legs } = transit[0].node;
  const index = 0;
  const edits = {
    no_entrance(s) {
      return s.filter((x) => x.feature?.__typename !== 'Entrance');
    },
    no_destination(s, i) {
      s[i].feature.to = null;
      return s;
    },
    empty_name(s, i) {
      s[i].feature.to.name = '';
      return s;
    },
    no_direction(s, i) {
      s[i].feature.verticalDirection = 'UNKNOWN';
      return s;
    },
    two_rides(s, i) {
      s.splice(i, 0, structuredClone(s[i]));
      return s;
    },
  };
  for (const [name, mutate] of Object.entries(edits)) {
    const changed = structuredClone(legs);
    const steps = changed[index].steps;
    const idx = steps.findIndex((x) => x.feature?.__typename === 'ElevatorUse');
    assert(idx >= 0);
    changed[index].steps = mutate(steps, idx);
    output.controls[name] = show('en', changed, index);
  }
  const c = output.controls;
  assert.deepEqual(c.no_entrance.defaultText, []);
  for (const item of [c.no_destination, c.empty_name])
    assert.deepEqual(item.defaultText, ['Elevator']);
  assert.deepEqual(c.no_direction.defaultText, ['Elevator to floor Fourth']);
  assert.deepEqual(c.two_rides.defaultText, []);
  assert.equal(c.two_rides.collapsed, true);
  assert.equal(c.two_rides.list.length, 2);
}
assert.equal(Object.keys(output.controls).length, 5);
assert.equal(Object.keys(output.captures).length, 96, 'Incomplete response set');
assert.equal(Object.values(output.captures).flat().length, 512, 'Unexpected walk count');
writeFileSync(out, JSON.stringify(output, null, 2) + '\n', { flag: 'wx' });
console.log(
  `PASS ${Object.keys(output.captures).length} responses, ${Object.values(output.captures).flat().length * 3} walk-leg renders in 3 languages, 5 controls`,
);
