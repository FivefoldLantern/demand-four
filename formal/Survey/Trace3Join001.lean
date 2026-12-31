import Survey.Trace3Join000
namespace DemandFour.Poly.T3
open Audit
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem calls241 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 0 3868 :=
  Audit.branch 3 11143186 (by decide +kernel) calls242

theorem calls253 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 17) 0) 11012113 2484 :=
  Audit.split (a := 491) (b := 1993) 4 (by decide +kernel) calls254 calls255

theorem calls251 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 17) 11012114 2661 :=
  Audit.split (a := 177) (b := 2484) 0 (by decide +kernel) calls252 calls253

theorem calls250 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 17) 0 2661 :=
  Audit.branch 3 11012114 (by decide +kernel) calls251

theorem calls256 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 17) 2686976001 2860 :=
  Audit.split (a := 994) (b := 1866) 19 (by decide +kernel) calls257 calls258

theorem calls249 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 2687107073 5521 :=
  Audit.split (a := 2661) (b := 2860) 17 (by decide +kernel) calls250 calls256

theorem calls240 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 2687139841 9389 :=
  Audit.split (a := 3868) (b := 5521) 15 (by decide +kernel) calls241 calls249

theorem calls227 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 2687140353 14054 :=
  Audit.split (a := 4665) (b := 9389) 9 (by decide +kernel) calls228 calls240

theorem calls225 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 2687140481 16319 :=
  Audit.split (a := 2265) (b := 14054) 7 (by decide +kernel) calls226 calls227

theorem calls224 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 0 16319 :=
  Audit.branch 16 2687140481 (by decide +kernel) calls225

theorem calls271 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 10) 1409368065 2544 :=
  Audit.split (a := 377) (b := 2167) 14 (by decide +kernel) calls272 calls273

theorem calls269 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 1409369089 2654 :=
  Audit.split (a := 110) (b := 2544) 10 (by decide +kernel) calls270 calls271

theorem calls267 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 1409369345 2912 :=
  Audit.split (a := 258) (b := 2654) 8 (by decide +kernel) calls268 calls269

theorem calls265 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 1409369409 3039 :=
  Audit.split (a := 127) (b := 2912) 6 (by decide +kernel) calls266 calls267

theorem calls264 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 0 3039 :=
  Audit.branch 6 1409369409 (by decide +kernel) calls265

theorem calls278 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 253953 3310 :=
  Audit.split (a := 1198) (b := 2112) 13 (by decide +kernel) calls279 calls280

theorem calls277 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 0 3310 :=
  Audit.branch 1 253953 (by decide +kernel) calls278

theorem calls289 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 9) 10) 11) 12) 721564991489 2911 :=
  Audit.split (a := 934) (b := 1977) 21 (by decide +kernel) calls290 calls291

theorem calls288 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 9) 10) 11) 12) 0 2911 :=
  Audit.branch 11 721564991489 (by decide +kernel) calls289

theorem calls287 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 9) 10) 11) 4097 2912 :=
  Audit.split (a := 2911) (b := 1) 12 (by decide +kernel) calls288 calls292

theorem calls285 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 9) 10) 6145 4585 :=
  Audit.split (a := 1673) (b := 2912) 11 (by decide +kernel) calls286 calls287

theorem calls283 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 9) 7169 6555 :=
  Audit.split (a := 1970) (b := 4585) 10 (by decide +kernel) calls284 calls285

theorem calls281 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 8) 7681 8160 :=
  Audit.split (a := 1605) (b := 6555) 9 (by decide +kernel) calls282 calls283

theorem calls276 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 6) 7937 11470 :=
  Audit.split (a := 3310) (b := 8160) 8 (by decide +kernel) calls277 calls281

theorem calls274 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 4) 8001 12461 :=
  Audit.split (a := 991) (b := 11470) 6 (by decide +kernel) calls275 calls276

theorem calls263 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0) 8017 15500 :=
  Audit.split (a := 3039) (b := 12461) 4 (by decide +kernel) calls264 calls274

theorem calls261 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 8018 16143 :=
  Audit.split (a := 643) (b := 15500) 0 (by decide +kernel) calls262 calls263

theorem calls260 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 0 16143 :=
  Audit.branch 0 8018 (by decide +kernel) calls261

theorem calls301 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 0) 4) 6) 245761 3107 :=
  Audit.split (a := 1272) (b := 1835) 14 (by decide +kernel) calls302 calls303

theorem calls299 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 0) 4) 245825 4996 :=
  Audit.split (a := 1889) (b := 3107) 6 (by decide +kernel) calls300 calls301

theorem calls297 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 0) 245841 6861 :=
  Audit.split (a := 1865) (b := 4996) 4 (by decide +kernel) calls298 calls299

theorem calls295 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 245842 9060 :=
  Audit.split (a := 2199) (b := 6861) 0 (by decide +kernel) calls296 calls297

theorem calls294 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 0 9060 :=
  Audit.branch 1 245842 (by decide +kernel) calls295

theorem calls310 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 0) 4) 229441 2652 :=
  Audit.split (a := 1408) (b := 1244) 6 (by decide +kernel) calls311 calls312

theorem calls308 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 0) 229457 4729 :=
  Audit.split (a := 2077) (b := 2652) 4 (by decide +kernel) calls309 calls310

theorem calls306 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 229458 6195 :=
  Audit.split (a := 1466) (b := 4729) 0 (by decide +kernel) calls307 calls308

theorem calls305 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 0 6195 :=
  Audit.branch 1 229458 (by decide +kernel) calls306

theorem calls319 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 6) 1040187393 2911 :=
  Audit.split (a := 1358) (b := 1553) 25 (by decide +kernel) calls320 calls321

theorem calls317 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 1040187457 2981 :=
  Audit.split (a := 70) (b := 2911) 6 (by decide +kernel) calls318 calls319

theorem calls316 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 0 2981 :=
  Audit.branch 5 1040187457 (by decide +kernel) calls317

theorem calls324 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 4) 196673 2308 :=
  Audit.split (a := 350) (b := 1958) 6 (by decide +kernel) calls325 calls326

theorem calls323 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 4) 0 2308 :=
  Audit.branch 1 196673 (by decide +kernel) calls324

theorem calls327 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 4) 196673 2562 :=
  Audit.split (a := 1905) (b := 657) 6 (by decide +kernel) calls328 calls329

theorem calls322 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0) 196689 4870 :=
  Audit.split (a := 2308) (b := 2562) 4 (by decide +kernel) calls323 calls327

theorem calls315 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 196690 7851 :=
  Audit.split (a := 2981) (b := 4870) 0 (by decide +kernel) calls316 calls322

theorem calls314 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 0 7851 :=
  Audit.branch 1 196690 (by decide +kernel) calls315

theorem calls332 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 17) 65618 2801 :=
  Audit.split (a := 1366) (b := 1435) 0 (by decide +kernel) calls333 calls334

theorem calls331 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 17) 0 2801 :=
  Audit.branch 1 65618 (by decide +kernel) calls332

theorem calls330 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 15) 671219713 4630 :=
  Audit.split (a := 2801) (b := 1829) 17 (by decide +kernel) calls331 calls335

theorem calls313 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 14) 671252481 12481 :=
  Audit.split (a := 7851) (b := 4630) 15 (by decide +kernel) calls314 calls330

theorem calls304 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 13) 671268865 18676 :=
  Audit.split (a := 6195) (b := 12481) 14 (by decide +kernel) calls305 calls313

theorem calls293 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 671277057 27736 :=
  Audit.split (a := 9060) (b := 18676) 13 (by decide +kernel) calls294 calls304

theorem calls259 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 671277185 43879 :=
  Audit.split (a := 16143) (b := 27736) 7 (by decide +kernel) calls260 calls293

theorem calls223 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 671277217 60198 :=
  Audit.split (a := 16319) (b := 43879) 5 (by decide +kernel) calls224 calls259

theorem calls189 : checked dataAudit (yes dataAudit (no dataAudit root 1) 2) 671277225 79892 :=
  Audit.split (a := 19694) (b := 60198) 3 (by decide +kernel) calls190 calls223

theorem calls188 : checked dataAudit (yes dataAudit (no dataAudit root 1) 2) 0 79892 :=
  Audit.branch 14 671277225 (by decide +kernel) calls189

theorem calls346 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 0) 3) 4) 8065 2659 :=
  Audit.split (a := 469) (b := 2190) 7 (by decide +kernel) calls347 calls348

theorem calls344 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 0) 3) 8081 4553 :=
  Audit.split (a := 1894) (b := 2659) 4 (by decide +kernel) calls345 calls346

theorem calls342 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 0) 8089 6785 :=
  Audit.split (a := 2232) (b := 4553) 3 (by decide +kernel) calls343 calls344

theorem calls340 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8090 7358 :=
  Audit.split (a := 573) (b := 6785) 0 (by decide +kernel) calls341 calls342

theorem calls339 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 0 7358 :=
  Audit.branch 0 8090 (by decide +kernel) calls340

theorem calls361 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 7) 10) 14) 1409351681 2735 :=
  Audit.split (a := 1362) (b := 1373) 16 (by decide +kernel) calls362 calls363

theorem calls359 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 7) 10) 1409368065 3411 :=
  Audit.split (a := 676) (b := 2735) 14 (by decide +kernel) calls360 calls361

theorem calls357 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 7) 1409369089 4124 :=
  Audit.split (a := 713) (b := 3411) 10 (by decide +kernel) calls358 calls359

theorem calls355 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 1409369217 4527 :=
  Audit.split (a := 403) (b := 4124) 7 (by decide +kernel) calls356 calls357

theorem calls354 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 0 4527 :=
  Audit.branch 6 1409369217 (by decide +kernel) calls355

theorem calls370 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 7) 13) 245761 2381 :=
  Audit.split (a := 701) (b := 1680) 14 (by decide +kernel) calls371 calls372

theorem calls368 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 7) 253953 3222 :=
  Audit.split (a := 841) (b := 2381) 13 (by decide +kernel) calls369 calls370

theorem calls366 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 254081 3806 :=
  Audit.split (a := 584) (b := 3222) 7 (by decide +kernel) calls367 calls368

theorem calls365 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 0 3806 :=
  Audit.branch 1 254081 (by decide +kernel) calls366

theorem calls375 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 7) 7681 2411 :=
  Audit.split (a := 1533) (b := 878) 9 (by decide +kernel) calls376 calls377

theorem calls373 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 4) 7809 3936 :=
  Audit.split (a := 1525) (b := 2411) 7 (by decide +kernel) calls374 calls375

theorem calls364 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 3) 7825 7742 :=
  Audit.split (a := 3806) (b := 3936) 4 (by decide +kernel) calls365 calls373

theorem calls353 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0) 7833 12269 :=
  Audit.split (a := 4527) (b := 7742) 3 (by decide +kernel) calls354 calls364

theorem calls351 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 7834 14377 :=
  Audit.split (a := 2108) (b := 12269) 0 (by decide +kernel) calls352 calls353

theorem calls350 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 0 14377 :=
  Audit.branch 0 7834 (by decide +kernel) calls351

theorem calls386 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 3) 4) 5571585 2313 :=
  Audit.split (a := 156) (b := 2157) 10 (by decide +kernel) calls387 calls388

theorem calls384 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 3) 5571601 2595 :=
  Audit.split (a := 282) (b := 2313) 4 (by decide +kernel) calls385 calls386

theorem calls382 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 5571609 2823 :=
  Audit.split (a := 228) (b := 2595) 3 (by decide +kernel) calls383 calls384

theorem calls381 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 0 2823 :=
  Audit.branch 2 5571609 (by decide +kernel) calls382

theorem calls393 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 7) 10) 6681 2956 :=
  Audit.split (a := 1724) (b := 1232) 3 (by decide +kernel) calls394 calls395

theorem calls392 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 7) 10) 0 2956 :=
  Audit.branch 0 6681 (by decide +kernel) calls393

theorem calls398 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 7) 10) 16) 1409286145 2537 :=
  Audit.split (a := 660) (b := 1877) 26 (by decide +kernel) calls399 calls400

theorem calls396 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 7) 10) 1409351681 3298 :=
  Audit.split (a := 761) (b := 2537) 16 (by decide +kernel) calls397 calls398

theorem calls391 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 7) 1409352705 6254 :=
  Audit.split (a := 2956) (b := 3298) 10 (by decide +kernel) calls392 calls396

theorem calls389 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0) 1409352833 7136 :=
  Audit.split (a := 882) (b := 6254) 7 (by decide +kernel) calls390 calls391

theorem calls380 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 1409352834 9959 :=
  Audit.split (a := 2823) (b := 7136) 0 (by decide +kernel) calls381 calls389

theorem calls379 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 0 9959 :=
  Audit.branch 6 1409352834 (by decide +kernel) calls380

theorem calls409 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 0) 7) 10) 6681 2924 :=
  Audit.split (a := 2281) (b := 643) 3 (by decide +kernel) calls410 calls411

theorem calls408 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 0) 7) 10) 0 2924 :=
  Audit.branch 0 6681 (by decide +kernel) calls409

theorem calls407 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 0) 7) 1409287169 4646 :=
  Audit.split (a := 2924) (b := 1722) 10 (by decide +kernel) calls408 calls412

theorem calls405 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 0) 1409287297 5028 :=
  Audit.split (a := 382) (b := 4646) 7 (by decide +kernel) calls406 calls407

theorem calls403 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 1409287298 6522 :=
  Audit.split (a := 1494) (b := 5028) 0 (by decide +kernel) calls404 calls405

theorem calls402 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 0 6522 :=
  Audit.branch 6 1409287298 (by decide +kernel) calls403

theorem calls415 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 18) 5243930 3005 :=
  Audit.split (a := 1404) (b := 1601) 0 (by decide +kernel) calls416 calls417

theorem calls414 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 18) 0 3005 :=
  Audit.branch 2 5243930 (by decide +kernel) calls415

theorem calls418 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 18) 1343225857 4073 :=
  Audit.split (a := 1952) (b := 2121) 20 (by decide +kernel) calls419 calls420

theorem calls413 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 16) 1343488001 7078 :=
  Audit.split (a := 3005) (b := 4073) 18 (by decide +kernel) calls414 calls418

theorem calls401 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 14) 1343553537 13600 :=
  Audit.split (a := 6522) (b := 7078) 16 (by decide +kernel) calls402 calls413

theorem calls378 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 8) 1343569921 23559 :=
  Audit.split (a := 9959) (b := 13600) 14 (by decide +kernel) calls379 calls401

theorem calls349 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 1343570177 37936 :=
  Audit.split (a := 14377) (b := 23559) 8 (by decide +kernel) calls350 calls378

theorem calls338 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 1343570241 45294 :=
  Audit.split (a := 7358) (b := 37936) 6 (by decide +kernel) calls339 calls349

theorem calls337 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 0 45294 :=
  Audit.branch 15 1343570241 (by decide +kernel) calls338

theorem calls435 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 10) 1409368065 2389 :=
  Audit.split (a := 271) (b := 2118) 14 (by decide +kernel) calls436 calls437

theorem calls433 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 1409369089 2454 :=
  Audit.split (a := 65) (b := 2389) 10 (by decide +kernel) calls434 calls435

theorem calls431 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 1409369345 2647 :=
  Audit.split (a := 193) (b := 2454) 8 (by decide +kernel) calls432 calls433

theorem calls429 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 1409369473 2777 :=
  Audit.split (a := 130) (b := 2647) 7 (by decide +kernel) calls430 calls431

theorem calls428 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 0 2777 :=
  Audit.branch 6 1409369473 (by decide +kernel) calls429

theorem calls444 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 253953 3266 :=
  Audit.split (a := 1100) (b := 2166) 13 (by decide +kernel) calls445 calls446

theorem calls443 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 0 3266 :=
  Audit.branch 1 253953 (by decide +kernel) calls444

theorem calls453 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 10) 11) 12) 360782495745 2901 :=
  Audit.split (a := 930) (b := 1971) 20 (by decide +kernel) calls454 calls455

theorem calls452 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 10) 11) 12) 0 2901 :=
  Audit.branch 10 360782495745 (by decide +kernel) calls453

theorem calls451 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 10) 11) 4097 2902 :=
  Audit.split (a := 2901) (b := 1) 12 (by decide +kernel) calls452 calls456

theorem calls449 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 10) 6145 4778 :=
  Audit.split (a := 1876) (b := 2902) 11 (by decide +kernel) calls450 calls451

theorem calls447 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 9) 7169 6548 :=
  Audit.split (a := 1770) (b := 4778) 10 (by decide +kernel) calls448 calls449

theorem calls442 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 8) 7681 9814 :=
  Audit.split (a := 3266) (b := 6548) 9 (by decide +kernel) calls443 calls447

theorem calls440 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 7) 7937 11840 :=
  Audit.split (a := 2026) (b := 9814) 8 (by decide +kernel) calls441 calls442

theorem calls438 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 4) 8065 12838 :=
  Audit.split (a := 998) (b := 11840) 7 (by decide +kernel) calls439 calls440

theorem calls427 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0) 8081 15615 :=
  Audit.split (a := 2777) (b := 12838) 4 (by decide +kernel) calls428 calls438

theorem calls425 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 8082 16275 :=
  Audit.split (a := 660) (b := 15615) 0 (by decide +kernel) calls426 calls427

theorem calls424 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 0 16275 :=
  Audit.branch 0 8082 (by decide +kernel) calls425

theorem calls463 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 0) 4) 5588225 2427 :=
  Audit.split (a := 230) (b := 2197) 8 (by decide +kernel) calls464 calls465

theorem calls462 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 0) 4) 0 2427 :=
  Audit.branch 2 5588225 (by decide +kernel) calls463

theorem calls461 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 0) 7953 4050 :=
  Audit.split (a := 2427) (b := 1623) 4 (by decide +kernel) calls462 calls466

theorem calls459 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 7954 4390 :=
  Audit.split (a := 340) (b := 4050) 0 (by decide +kernel) calls460 calls461

theorem calls458 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 0 4390 :=
  Audit.branch 0 7954 (by decide +kernel) calls459

theorem calls473 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 0) 4) 7937 2359 :=
  Audit.split (a := 421) (b := 1938) 8 (by decide +kernel) calls474 calls475

theorem calls472 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 0) 4) 0 2359 :=
  Audit.branch 0 7937 (by decide +kernel) calls473

theorem calls471 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 0) 245777 3395 :=
  Audit.split (a := 2359) (b := 1036) 4 (by decide +kernel) calls472 calls476

theorem calls469 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit root 1) 2) 5) 6) 3) 7) 13) 245778 4937 :=
  Audit.split (a := 1542) (b := 3395) 0 (by decide +kernel) calls470 calls471

end DemandFour.Poly.T3
