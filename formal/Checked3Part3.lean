import Search.C3x20
import Search.C3x21
import Search.C3x22
import Search.C3x23
import Search.C3x24
import Search.C3x25
import PolyData3
import ProofTree

namespace DemandFour.Poly.T3
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem node221 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node219 node220

theorem node222 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node218 node221

theorem node223 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) :=
  branch 3 (by decide +kernel) node217 node222

theorem node229 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) 0) 5) :=
  branch 6 (by decide +kernel) node227 node228

theorem node230 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) 0) :=
  branch 5 (by decide +kernel) node226 node229

theorem node231 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node225 node230

theorem node232 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node224 node231

theorem node235 : passed m (takeYes m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node233 node234

theorem node237 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node235 node236

theorem node238 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) :=
  branch 3 (by decide +kernel) node232 node237

theorem node239 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) :=
  branch 1 (by decide +kernel) node223 node238

theorem node242 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 19 (by decide +kernel) node240 node241

theorem node245 : passed m (takeYes m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 19 (by decide +kernel) node243 node244

theorem node248 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node246 node247

theorem node249 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node245 node248

theorem node250 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) :=
  branch 3 (by decide +kernel) node242 node249

theorem node254 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) 19) :=
  branch 21 (by decide +kernel) node252 node253

theorem node255 : passed m (takeYes m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 19 (by decide +kernel) node251 node254

theorem node259 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) 0) :=
  branch 5 (by decide +kernel) node257 node258

theorem node260 : passed m (takeNo m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node256 node259

theorem node261 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node255 node260

theorem node264 : passed m (takeYes m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) 15) :=
  branch 0 (by decide +kernel) node262 node263

theorem node266 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) 3) :=
  branch 15 (by decide +kernel) node264 node265

theorem node267 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) 1) :=
  branch 3 (by decide +kernel) node261 node266

theorem node268 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) 31) :=
  branch 1 (by decide +kernel) node250 node267

theorem node269 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m start 14) 17) 7) 9) 29) :=
  branch 31 (by decide +kernel) node239 node268

theorem node339 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 2) 0) 8) 10) :=
  branch 1 (by decide +kernel) node337 node338

theorem node340 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 2) 0) 8) :=
  branch 10 (by decide +kernel) node336 node339

theorem node341 : passed m (takeNo m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 2) 0) :=
  branch 8 (by decide +kernel) node335 node340

theorem node342 : passed m (takeNo m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 2) :=
  branch 0 (by decide +kernel) node334 node341

theorem node343 : passed m (takeYes m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) :=
  branch 2 (by decide +kernel) node333 node342

theorem node349 : passed m (takeNo m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 8) 10) 34) :=
  branch 36 (by decide +kernel) node347 node348

theorem node350 : passed m (takeNo m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 8) 10) :=
  branch 34 (by decide +kernel) node346 node349

theorem node351 : passed m (takeNo m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) 8) :=
  branch 10 (by decide +kernel) node345 node350

theorem node352 : passed m (takeNo m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) 20) :=
  branch 8 (by decide +kernel) node344 node351

theorem node353 : passed m (takeYes m (takeNo m (takeYes m (takeNo m start 14) 5) 16) 6) :=
  branch 20 (by decide +kernel) node343 node352

end DemandFour.Poly.T3
