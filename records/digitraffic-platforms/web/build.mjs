// SPDX-License-Identifier: MIT
import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
import {unzipSync} from 'fflate';
import {build} from 'esbuild';
process.chdir(fileURLToPath(new URL('.',import.meta.url)));
const read = path => fs.readFileSync(path,'utf8');
const sample = '../evidence/';
const stops = unzipSync(fs.readFileSync(sample+'schedule.zip'),{filter:f=>f.name === 'stops.txt'})['stops.txt'];
const inputs = [['stops.txt', Buffer.from(stops).toString('base64')]];
for (const file of Object.keys(JSON.parse(read(sample+'sources.json')).updates).sort())
  inputs.push([file,fs.readFileSync(sample+file).toString('base64')]);
const result = await build({
  entryPoints:['client.mjs'], bundle:true, format:'iife', minify:true, write:false, target:'es2022',
  platform:'browser', legalComments:'inline', define:{EXAMPLE_DATA:JSON.stringify(inputs)}
});
const manifest = JSON.parse(read('package.json'));
const third = Object.entries(manifest.dependencies)
  .map(([dep,v])=>dep+' '+v+'\n\n'+read('node_modules/'+dep+'/LICENSE').trim()).join('\n\n')+'\n';
fs.writeFileSync('THIRD_PARTY.txt',third);
const text = read('../LICENSE-CODE')+'\n'+third;
const html = read('index.html')
  .replace('/*STYLE*/',()=>read('style.css'))
  .replace('<!--LICENSES-->',()=>text.replaceAll('&','&amp;').replaceAll('<','&lt;'))
  .replace('/*BUNDLE*/',()=>result.outputFiles[0].text.replace(/<\/script/gi,'<\\/script'));
fs.writeFileSync('../railcheck.html',html);
console.log('Built railcheck.html with',inputs.length-1,'archived TripUpdates files.');
