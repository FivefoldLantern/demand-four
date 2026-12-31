import Survey.Trace3Part000
import Survey.Trace3Part001
import Survey.Trace3Part002
import Survey.Trace3Part003
import Survey.Trace3Part004
import Survey.Trace3Part005
import Survey.Trace3Part006
import Survey.Trace3Part007
import Survey.Trace3Part008
import Survey.Trace3Part009
import Survey.Trace3Part010
import Survey.Trace3Part011
import Survey.Trace3Part012
import Survey.Trace3Part013
import Survey.Trace3Part014
import Survey.Trace3Part015
import Survey.Trace3Part016
import Survey.Trace3Part017
import Survey.Trace3Part018
import Survey.Trace3Part019
import Survey.Trace3Part020
import Survey.Trace3Part021
import Survey.Trace3Part022
import Survey.Trace3Part023
import Survey.Trace3Part024
import Survey.Trace3Part025
import Survey.Trace3Part026
import Survey.Trace3Part027
import Survey.Trace3Part028
import Survey.Trace3Part029
import Survey.Trace3Part030
import Survey.Trace3Part031
import Survey.Trace3Part032
import Survey.Trace3Part033
import Survey.Trace3Part034
import Survey.Trace3Part035
import Survey.Trace3Part036
import Survey.Trace3Part037
import Survey.Trace3Part038
import Survey.Trace3Part039
import Survey.Trace3Part040
import Survey.Trace3Part041
import Survey.Trace3Part042
import Survey.Trace3Part043
import Survey.Trace3Part044
import Survey.Trace3Part045
import Survey.Trace3Part046
import Survey.Trace3Part047
import Survey.Trace3Part048
import Survey.Trace3Part049
import Survey.Trace3Part050
namespace DemandFour.Poly.T3
open Audit
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem calls25 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 5) 6) 7) 15) 17) 2818572289 2431 :=
  Audit.split (a := 1109) (b := 1322) 27 (by decide +kernel) calls26 calls27

theorem calls23 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 5) 6) 7) 15) 2818703361 2776 :=
  Audit.split (a := 345) (b := 2431) 17 (by decide +kernel) calls24 calls25

theorem calls21 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 5) 6) 7) 2818736129 2998 :=
  Audit.split (a := 222) (b := 2776) 15 (by decide +kernel) calls22 calls23

theorem calls19 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 5) 6) 2818736257 3076 :=
  Audit.split (a := 78) (b := 2998) 7 (by decide +kernel) calls20 calls21

theorem calls17 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 5) 2818736321 3194 :=
  Audit.split (a := 118) (b := 3076) 6 (by decide +kernel) calls18 calls19

theorem calls15 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0) 2818736353 3445 :=
  Audit.split (a := 251) (b := 3194) 5 (by decide +kernel) calls16 calls17

theorem calls13 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 2818736354 3480 :=
  Audit.split (a := 35) (b := 3445) 0 (by decide +kernel) calls14 calls15

theorem calls12 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 0 3480 :=
  Audit.branch 7 2818736354 (by decide +kernel) calls13

theorem calls32 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 17) 19) 171809177601 2901 :=
  Audit.split (a := 2119) (b := 782) 21 (by decide +kernel) calls33 calls34

theorem calls30 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 17) 171809701889 4652 :=
  Audit.split (a := 1751) (b := 2901) 19 (by decide +kernel) calls31 calls32

theorem calls28 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 11) 171809832961 6605 :=
  Audit.split (a := 1953) (b := 4652) 17 (by decide +kernel) calls29 calls30

theorem calls11 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 9) 171809835009 10085 :=
  Audit.split (a := 3480) (b := 6605) 11 (by decide +kernel) calls12 calls28

theorem calls9 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 4) 171809835521 11855 :=
  Audit.split (a := 1770) (b := 10085) 9 (by decide +kernel) calls10 calls11

theorem calls7 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit root 1) 2) 3) 171809835537 12870 :=
  Audit.split (a := 1015) (b := 11855) 4 (by decide +kernel) calls8 calls9

theorem calls5 : checked dataAudit (yes dataAudit (yes dataAudit root 1) 2) 171809835545 13803 :=
  Audit.split (a := 933) (b := 12870) 3 (by decide +kernel) calls6 calls7

theorem calls4 : checked dataAudit (yes dataAudit (yes dataAudit root 1) 2) 0 13803 :=
  Audit.branch 18 171809835545 (by decide +kernel) calls5

theorem calls49 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 7) 9) 11175937 2320 :=
  Audit.split (a := 531) (b := 1789) 11 (by decide +kernel) calls50 calls51

theorem calls47 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 7) 11176449 3431 :=
  Audit.split (a := 1111) (b := 2320) 9 (by decide +kernel) calls48 calls49

theorem calls45 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 11176577 3867 :=
  Audit.split (a := 436) (b := 3431) 7 (by decide +kernel) calls46 calls47

theorem calls44 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 0 3867 :=
  Audit.branch 3 11176577 (by decide +kernel) calls45

theorem calls58 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 16) 5505025 3081 :=
  Audit.split (a := 1871) (b := 1210) 18 (by decide +kernel) calls59 calls60

theorem calls56 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 5570561 4360 :=
  Audit.split (a := 1279) (b := 3081) 16 (by decide +kernel) calls57 calls58

theorem calls55 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 0 4360 :=
  Audit.branch 2 5570561 (by decide +kernel) calls56

theorem calls63 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 16) 5505025 2429 :=
  Audit.split (a := 903) (b := 1526) 18 (by decide +kernel) calls64 calls65

theorem calls62 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 16) 0 2429 :=
  Audit.branch 2 5505025 (by decide +kernel) calls63

theorem calls66 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 16) 5505025 2531 :=
  Audit.split (a := 1844) (b := 687) 18 (by decide +kernel) calls67 calls68

theorem calls61 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 14) 5570561 4960 :=
  Audit.split (a := 2429) (b := 2531) 16 (by decide +kernel) calls62 calls66

theorem calls54 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 10) 5586945 9320 :=
  Audit.split (a := 4360) (b := 4960) 14 (by decide +kernel) calls55 calls61

theorem calls52 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 8) 5587969 11443 :=
  Audit.split (a := 2123) (b := 9320) 10 (by decide +kernel) calls53 calls54

theorem calls43 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 6) 5588225 15310 :=
  Audit.split (a := 3867) (b := 11443) 8 (by decide +kernel) calls44 calls52

theorem calls41 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 3) 5588289 17341 :=
  Audit.split (a := 2031) (b := 15310) 6 (by decide +kernel) calls42 calls43

theorem calls39 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0) 5588297 18309 :=
  Audit.split (a := 968) (b := 17341) 3 (by decide +kernel) calls40 calls41

theorem calls37 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 5588298 20374 :=
  Audit.split (a := 2065) (b := 18309) 0 (by decide +kernel) calls38 calls39

theorem calls36 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 0 20374 :=
  Audit.branch 2 5588298 (by decide +kernel) calls37

theorem calls81 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 0) 6) 11) 360782495745 2531 :=
  Audit.split (a := 671) (b := 1860) 20 (by decide +kernel) calls82 calls83

theorem calls79 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 0) 6) 360782497793 3172 :=
  Audit.split (a := 641) (b := 2531) 11 (by decide +kernel) calls80 calls81

theorem calls77 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 0) 360782497857 3520 :=
  Audit.split (a := 348) (b := 3172) 6 (by decide +kernel) calls78 calls79

theorem calls75 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 360782497858 3699 :=
  Audit.split (a := 179) (b := 3520) 0 (by decide +kernel) calls76 calls77

theorem calls74 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 0 3699 :=
  Audit.branch 10 360782497858 (by decide +kernel) calls75

theorem calls90 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 0) 3) 31459329 2977 :=
  Audit.split (a := 1751) (b := 1226) 11 (by decide +kernel) calls91 calls92

theorem calls88 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 0) 31459337 3425 :=
  Audit.split (a := 448) (b := 2977) 3 (by decide +kernel) calls89 calls90

theorem calls86 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 31459338 3604 :=
  Audit.split (a := 179) (b := 3425) 0 (by decide +kernel) calls87 calls88

theorem calls85 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 0 3604 :=
  Audit.branch 4 31459338 (by decide +kernel) calls86

theorem calls95 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 22) 27265034 2359 :=
  Audit.split (a := 148) (b := 2211) 0 (by decide +kernel) calls96 calls97

theorem calls94 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 22) 0 2359 :=
  Audit.branch 4 27265034 (by decide +kernel) calls95

theorem calls98 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 22) 343622549505 2475 :=
  Audit.split (a := 985) (b := 1490) 23 (by decide +kernel) calls99 calls100

theorem calls93 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 20) 343626743809 4834 :=
  Audit.split (a := 2359) (b := 2475) 22 (by decide +kernel) calls94 calls98

theorem calls84 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 12) 343627792385 8438 :=
  Audit.split (a := 3604) (b := 4834) 20 (by decide +kernel) calls85 calls93

theorem calls73 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 343627796481 12137 :=
  Audit.split (a := 3699) (b := 8438) 12 (by decide +kernel) calls74 calls84

theorem calls71 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 343627797505 14191 :=
  Audit.split (a := 2054) (b := 12137) 10 (by decide +kernel) calls72 calls73

theorem calls70 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 0 14191 :=
  Audit.branch 19 343627797505 (by decide +kernel) calls71

theorem calls117 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 14) 16) 1409286145 2374 :=
  Audit.split (a := 1051) (b := 1323) 26 (by decide +kernel) calls118 calls119

theorem calls115 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 14) 1409351681 2720 :=
  Audit.split (a := 346) (b := 2374) 16 (by decide +kernel) calls116 calls117

theorem calls113 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 1409368065 2942 :=
  Audit.split (a := 222) (b := 2720) 14 (by decide +kernel) calls114 calls115

theorem calls111 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 1409368193 3049 :=
  Audit.split (a := 107) (b := 2942) 7 (by decide +kernel) calls112 calls113

theorem calls109 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 1409368257 3136 :=
  Audit.split (a := 87) (b := 3049) 6 (by decide +kernel) calls110 calls111

theorem calls107 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 1409368289 3387 :=
  Audit.split (a := 251) (b := 3136) 5 (by decide +kernel) calls108 calls109

theorem calls106 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 0 3387 :=
  Audit.branch 6 1409368289 (by decide +kernel) calls107

theorem calls124 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 5586945 2563 :=
  Audit.split (a := 748) (b := 1815) 14 (by decide +kernel) calls125 calls126

theorem calls122 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 5587009 2713 :=
  Audit.split (a := 150) (b := 2563) 6 (by decide +kernel) calls123 calls124

theorem calls121 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 0 2713 :=
  Audit.branch 2 5587009 (by decide +kernel) calls122

theorem calls131 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 5586945 2576 :=
  Audit.split (a := 505) (b := 2071) 14 (by decide +kernel) calls132 calls133

theorem calls130 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 0 2576 :=
  Audit.branch 2 5586945 (by decide +kernel) calls131

theorem calls140 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 13) 14) 229377 2545 :=
  Audit.split (a := 777) (b := 1768) 15 (by decide +kernel) calls141 calls142

theorem calls138 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 13) 245761 3780 :=
  Audit.split (a := 1235) (b := 2545) 14 (by decide +kernel) calls139 calls140

theorem calls136 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 253953 5311 :=
  Audit.split (a := 1531) (b := 3780) 13 (by decide +kernel) calls137 calls138

theorem calls135 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 0 5311 :=
  Audit.branch 1 253953 (by decide +kernel) calls136

theorem calls145 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 11) 253953 2381 :=
  Audit.split (a := 616) (b := 1765) 13 (by decide +kernel) calls146 calls147

theorem calls144 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 11) 0 2381 :=
  Audit.branch 1 253953 (by decide +kernel) calls145

theorem calls143 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 9) 6145 2655 :=
  Audit.split (a := 2381) (b := 274) 11 (by decide +kernel) calls144 calls148

theorem calls134 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 7) 6657 7966 :=
  Audit.split (a := 5311) (b := 2655) 9 (by decide +kernel) calls135 calls143

theorem calls129 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6) 6785 10542 :=
  Audit.split (a := 2576) (b := 7966) 7 (by decide +kernel) calls130 calls134

theorem calls127 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 5) 6849 11201 :=
  Audit.split (a := 659) (b := 10542) 6 (by decide +kernel) calls128 calls129

theorem calls120 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 3) 6881 13914 :=
  Audit.split (a := 2713) (b := 11201) 5 (by decide +kernel) calls121 calls127

theorem calls105 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0) 6889 17301 :=
  Audit.split (a := 3387) (b := 13914) 3 (by decide +kernel) calls106 calls120

theorem calls103 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 6890 17970 :=
  Audit.split (a := 669) (b := 17301) 0 (by decide +kernel) calls104 calls105

theorem calls102 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 0 17970 :=
  Audit.branch 0 6890 (by decide +kernel) calls103

theorem calls157 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 0) 3) 6) 5521409 2409 :=
  Audit.split (a := 1256) (b := 1153) 14 (by decide +kernel) calls158 calls159

theorem calls155 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 0) 3) 5521473 3601 :=
  Audit.split (a := 1192) (b := 2409) 6 (by decide +kernel) calls156 calls157

theorem calls153 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 0) 5521481 5480 :=
  Audit.split (a := 1879) (b := 3601) 3 (by decide +kernel) calls154 calls155

theorem calls151 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 5521482 6497 :=
  Audit.split (a := 1017) (b := 5480) 0 (by decide +kernel) calls152 calls153

theorem calls150 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 0 6497 :=
  Audit.branch 2 5521482 (by decide +kernel) calls151

theorem calls164 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 0) 1409302753 2608 :=
  Audit.split (a := 511) (b := 2097) 5 (by decide +kernel) calls165 calls166

theorem calls163 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 0) 0 2608 :=
  Audit.branch 6 1409302753 (by decide +kernel) calls164

theorem calls169 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 0) 3) 5259329 3512 :=
  Audit.split (a := 1793) (b := 1719) 6 (by decide +kernel) calls170 calls171

theorem calls167 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 0) 5259337 5083 :=
  Audit.split (a := 1571) (b := 3512) 3 (by decide +kernel) calls168 calls169

theorem calls162 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 5259338 7691 :=
  Audit.split (a := 2608) (b := 5083) 0 (by decide +kernel) calls163 calls167

theorem calls161 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 0 7691 :=
  Audit.branch 2 5259338 (by decide +kernel) calls162

theorem calls178 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 0) 3) 4210753 2352 :=
  Audit.split (a := 1812) (b := 540) 6 (by decide +kernel) calls179 calls180

theorem calls176 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 0) 4210761 4371 :=
  Audit.split (a := 2019) (b := 2352) 3 (by decide +kernel) calls177 calls178

theorem calls174 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 4210762 6533 :=
  Audit.split (a := 2162) (b := 4371) 0 (by decide +kernel) calls175 calls176

theorem calls173 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 0 6533 :=
  Audit.branch 2 4210762 (by decide +kernel) calls174

theorem calls183 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 22) 16458 2784 :=
  Audit.split (a := 1467) (b := 1317) 0 (by decide +kernel) calls184 calls185

theorem calls182 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 22) 0 2784 :=
  Audit.branch 2 16458 (by decide +kernel) calls183

theorem calls181 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 20) 85903540225 4256 :=
  Audit.split (a := 2784) (b := 1472) 22 (by decide +kernel) calls182 calls186

theorem calls172 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 18) 85904588801 10789 :=
  Audit.split (a := 6533) (b := 4256) 20 (by decide +kernel) calls173 calls181

theorem calls160 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 16) 85904850945 18480 :=
  Audit.split (a := 7691) (b := 10789) 18 (by decide +kernel) calls161 calls172

theorem calls149 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 10) 85904916481 24977 :=
  Audit.split (a := 6497) (b := 18480) 16 (by decide +kernel) calls150 calls160

theorem calls101 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 8) 85904917505 42947 :=
  Audit.split (a := 17970) (b := 24977) 10 (by decide +kernel) calls102 calls149

theorem calls69 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit root 1) 2) 4) 85904917761 57138 :=
  Audit.split (a := 14191) (b := 42947) 8 (by decide +kernel) calls70 calls101

theorem calls35 : checked dataAudit (no dataAudit (yes dataAudit root 1) 2) 85904917777 77512 :=
  Audit.split (a := 20374) (b := 57138) 4 (by decide +kernel) calls36 calls69

theorem calls3 : checked dataAudit (yes dataAudit root 1) 85904917781 91315 :=
  Audit.split (a := 13803) (b := 77512) 2 (by decide +kernel) calls4 calls35

theorem calls2 : checked dataAudit (yes dataAudit root 1) 0 91315 :=
  Audit.branch 17 85904917781 (by decide +kernel) calls3

theorem calls201 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 10) 11) 32509953 2418 :=
  Audit.split (a := 793) (b := 1625) 12 (by decide +kernel) calls202 calls203

theorem calls199 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 10) 32512001 2992 :=
  Audit.split (a := 574) (b := 2418) 11 (by decide +kernel) calls200 calls201

theorem calls197 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 32513025 3584 :=
  Audit.split (a := 592) (b := 2992) 10 (by decide +kernel) calls198 calls199

theorem calls196 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 0 3584 :=
  Audit.branch 4 32513025 (by decide +kernel) calls197

theorem calls214 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 14) 15) 196609 2851 :=
  Audit.split (a := 1708) (b := 1143) 16 (by decide +kernel) calls215 calls216

theorem calls212 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 14) 229377 3798 :=
  Audit.split (a := 947) (b := 2851) 15 (by decide +kernel) calls213 calls214

theorem calls210 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 245761 4924 :=
  Audit.split (a := 1126) (b := 3798) 14 (by decide +kernel) calls211 calls212

theorem calls209 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 0 4924 :=
  Audit.branch 1 245761 (by decide +kernel) calls210

theorem calls219 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 14) 229377 2542 :=
  Audit.split (a := 648) (b := 1894) 15 (by decide +kernel) calls220 calls221

theorem calls218 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 14) 0 2542 :=
  Audit.branch 1 229377 (by decide +kernel) calls219

theorem calls217 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 13) 245761 4567 :=
  Audit.split (a := 2542) (b := 2025) 14 (by decide +kernel) calls218 calls222

theorem calls208 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 7) 253953 9491 :=
  Audit.split (a := 4924) (b := 4567) 13 (by decide +kernel) calls209 calls217

theorem calls206 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 6) 254081 11522 :=
  Audit.split (a := 2031) (b := 9491) 7 (by decide +kernel) calls207 calls208

theorem calls204 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 5) 254145 13176 :=
  Audit.split (a := 1654) (b := 11522) 6 (by decide +kernel) calls205 calls206

theorem calls195 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 4) 254177 16760 :=
  Audit.split (a := 3584) (b := 13176) 5 (by decide +kernel) calls196 calls204

theorem calls193 : checked dataAudit (no dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0) 254193 17744 :=
  Audit.split (a := 984) (b := 16760) 4 (by decide +kernel) calls194 calls195

theorem calls191 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 254194 19694 :=
  Audit.split (a := 1950) (b := 17744) 0 (by decide +kernel) calls192 calls193

theorem calls190 : checked dataAudit (yes dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 0 19694 :=
  Audit.branch 1 254194 (by decide +kernel) calls191

theorem calls237 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 0) 6) 11) 15) 2818703361 2670 :=
  Audit.split (a := 1311) (b := 1359) 17 (by decide +kernel) calls238 calls239

theorem calls235 : checked dataAudit (no dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 0) 6) 11) 2818736129 3356 :=
  Audit.split (a := 686) (b := 2670) 15 (by decide +kernel) calls236 calls237

theorem calls233 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 0) 6) 2818738177 4080 :=
  Audit.split (a := 724) (b := 3356) 11 (by decide +kernel) calls234 calls235

theorem calls231 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 0) 2818738241 4480 :=
  Audit.split (a := 400) (b := 4080) 6 (by decide +kernel) calls232 calls233

theorem calls229 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 2818738242 4665 :=
  Audit.split (a := 185) (b := 4480) 0 (by decide +kernel) calls230 calls231

theorem calls228 : checked dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 0 4665 :=
  Audit.branch 7 2818738242 (by decide +kernel) calls229

theorem calls246 : checked dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 0) 4) 11143169 3054 :=
  Audit.split (a := 1621) (b := 1433) 11 (by decide +kernel) calls247 calls248

theorem calls244 : checked dataAudit (no dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 0) 11143185 3640 :=
  Audit.split (a := 586) (b := 3054) 4 (by decide +kernel) calls245 calls246

theorem calls242 : checked dataAudit (yes dataAudit (no dataAudit (no dataAudit (yes dataAudit (no dataAudit (yes dataAudit (no dataAudit root 1) 2) 3) 5) 7) 9) 15) 11143186 3868 :=
  Audit.split (a := 228) (b := 3640) 0 (by decide +kernel) calls243 calls244

end DemandFour.Poly.T3
