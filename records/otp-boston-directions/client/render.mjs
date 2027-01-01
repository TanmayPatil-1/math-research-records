/**
 * Assemble the unmodified Digitransit components with isolated dependencies.
 * Only the named stubs below are replaced. Everything else must resolve.
 */
import { createRequire } from 'node:module';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';

const here = dirname(fileURLToPath(import.meta.url));
const dependencies = resolve(
  process.env.STEP_NODE_MODULES || join(here, 'node_modules'),
);
const { build } = createRequire(import.meta.url)(join(dependencies, 'esbuild'));
const stub = {
  '../../utils/shapes': 'export const legShape = { isRequired: null };',
  '../../hooks/ConfigContext':
    'export const useConfigContext = () => ({ colors: { primary: "#123456" } });',
  '../../utils/legUtils': `
    export const legTime = t => Date.parse(t.scheduledTime);
    export const legTimeStr = t => t.scheduledTime.slice(11, 16);
    export const legDestination = () => '';
    export const viaAwareDestination = (_intl, _d, name) => ({to:'',destination:name});
    export const isCallAgencyLeg = () => false, isTaxiLeg = () => false;
    export const getValidatedLegName = name => name;
    export const legPlaceAddress = () => ['', ''];
    export const isBikeOrScooterRentalLeg = () => false;
    export const rentalNetworkId = () => undefined;`,
  '../../utils/alertUtils':
    'export const getActiveAlertSeverityLevel = () => undefined;',
  '../../../shared/utils/path': 'export const PREFIX_STOPS = "stops";',
  '../../../shared/utils/vehicleRentalUtils': `
    export const RentalNetworkType = { Scooter: 'scooter' };
    export const getRentalNetworkConfig = () => ({});`,
  '../../../shared/utils/geo-utils':
    'export const displayDistance = value => value + " m";',
  '../../utils/timeUtils':
    'export const durationToString = (_, ms) => ms / 1000 + " s";',
  '../../shared/utils/analyticsUtils':
    'export const addAnalyticsEvent = () => {throw Error("analytics disabled")};',
};
for (const name of [
  './LegCircleLine',
  './LegCircleLineWithIcon',
  './LegTimeColumn',
  '../PlatformNumber',
  './WalkLegDetails',
  '../ServiceAlertIcon',
  './VehicleRentalLeg',
  './WalkLegOrigin',
  './AddressPlace',
  './LegPlaceLink',
])
  stub[name] = 'export default function UnusedChrome() { return null; }';

const temp = mkdtempSync(join(tmpdir(), 'otp-row-'));
try {
  const file = join(temp, 'app.cjs');
  const result = await build({
    entryPoints: [join(here, 'app.jsx')],
    absWorkingDir: here,
    bundle: true,
    write: false,
    format: 'cjs',
    platform: 'node',
    nodePaths: [dependencies],
    jsx: 'automatic',
    target: ['node22'],
    define: { 'process.env.NODE_ENV': '"production"' },
    plugins: [
      {
        name: 'isolated-layout',
        setup(b) {
          b.onResolve({ filter: /.*/ }, ({ path, importer }) => {
            if (
              !importer.includes('digitransit-ui') ||
              !Object.hasOwn(stub, path)
            )
              return;
            return { path, namespace: 'missing-generic-context' };
          });
          b.onLoad(
            { filter: /.*/, namespace: 'missing-generic-context' },
            ({ path }) => ({ contents: stub[path] }),
          );
        },
      },
    ],
  });
  writeFileSync(file, result.outputFiles[0].contents);
  const res = spawnSync(
    process.execPath,
    [file, ...process.argv.slice(2)],
    {
      stdio: 'inherit',
      timeout: 60000,
    },
  );
  if (res.error) throw res.error;
  if (res.status !== 0) process.exitCode = 1;
} finally {
  rmSync(temp, { recursive: true });
}
