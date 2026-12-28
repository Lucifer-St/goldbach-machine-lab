import LC18PivotSealFold

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem blocked2_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) (hw : tag w = 1) : False :=
  exhaust v [1512344889221147787783,4722366482869645213696,8,16,32,64,128,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,2361183241434822606848]
    ⟨W1 g hw,
    fun f => cut290 g (bit hu rfl) f (bit hw rfl),
    fun f => cut291 g (bit hu rfl) f (bit hw rfl),
    fun f => cut292 g (bit hu rfl) f (bit hw rfl),
    fun f => cut293 g (bit hu rfl) f (bit hw rfl),
    fun f => cut294 g (bit hu rfl) f (bit hw rfl),
    fun f => cut295 g (bit hu rfl) f (bit hw rfl),
    fun f => cut296 g (bit hu rfl) f (bit hw rfl),
    fun f => cut297 g (bit hu rfl) f (bit hw rfl),
    fun f => cut298 g (bit hu rfl) f (bit hw rfl),
    fun f => cut299 g (bit hu rfl) f (bit hw rfl),
    fun f => cut300 g (bit hu rfl) f (bit hw rfl),
    fun f => cut301 g (bit hu rfl) f (bit hw rfl),
    fun f => cut302 g (bit hu rfl) f (bit hw rfl),
    fun f => cut303 g (bit hu rfl) f (bit hw rfl),
    fun f => cut304 g (bit hu rfl) f (bit hw rfl),
    fun f => cut305 g (bit hu rfl) f (bit hw rfl),
    fun f => cut306 g (bit hu rfl) f (bit hw rfl),
    fun f => cut307 g (bit hu rfl) f (bit hw rfl),
    fun f => cut308 g (bit hu rfl) f (bit hw rfl),
    fun f => cut309 g (bit hu rfl) f (bit hw rfl),
    fun f => cut310 g (bit hu rfl) f (bit hw rfl),
    fun f => cut311 g (bit hu rfl) f (bit hw rfl),
    fun f => cut312 g (bit hu rfl) f (bit hw rfl),
    fun f => cut313 g (bit hu rfl) f (bit hw rfl),
    fun f => cut314 g (bit hu rfl) f (bit hw rfl),
    fun f => cut315 g (bit hu rfl) f (bit hw rfl),
    fun f => cut316 g (bit hu rfl) f (bit hw rfl),
    fun f => cut317 g (bit hu rfl) f (bit hw rfl),
    fun f => cut318 g (bit hu rfl) f (bit hw rfl),
    fun f => cut319 g (bit hu rfl) f (bit hw rfl),
    fun f => cut320 g (bit hu rfl) f (bit hw rfl),
    fun f => cut321 g (bit hu rfl) f (bit hw rfl),
    fun f => cut322 g (bit hu rfl) f (bit hw rfl),
    fun f => cut323 g (bit hu rfl) f (bit hw rfl),
    fun f => cut324 g (bit hu rfl) f (bit hw rfl),
    fun f => cut325 g (bit hu rfl) f (bit hw rfl),
    fun f => cut326 g (bit hu rfl) f (bit hw rfl),
    fun f => cut327 g (bit hu rfl) f (bit hw rfl),
    fun f => cut328 g (bit hu rfl) f (bit hw rfl),
    fun f => cut329 g (bit hu rfl) f (bit hw rfl),
    fun f => cut330 g (bit hu rfl) f (bit hw rfl),
    fun f => cut331 g (bit hu rfl) f (bit hw rfl),
    fun f => cut332 g (bit hu rfl) f (bit hw rfl),
    fun f => cut335 g (bit hu rfl) f (bit hw rfl),
    fun f => cut336 g (bit hu rfl) f (bit hw rfl),
    fun f => cut337 g (bit hu rfl) f (bit hw rfl),
    fun f => cut338 g (bit hu rfl) f (bit hw rfl),
    fun f => cut339 g (bit hu rfl) f (bit hw rfl),
    fun f => cut340 g (bit hu rfl) f (bit hw rfl),
    fun f => cut341 g (bit hu rfl) f (bit hw rfl),
    fun f => cut342 g (bit hu rfl) f (bit hw rfl),
    fun f => cut343 g (bit hu rfl) f (bit hw rfl),
    fun f => cut344 g (bit hu rfl) f (bit hw rfl),
    fun f => cut347 g (bit hu rfl) f (bit hw rfl),
    fun f => cut350 g (bit hu rfl) f (bit hw rfl),
    fun f => cut353 g (bit hu rfl) f (bit hw rfl),
    fun f => cut356 g (bit hu rfl) f (bit hw rfl),
    fun f => cut359 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked2_8 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) (hw : tag w = 8) : False :=
  exhaust v [2147604603075148382724,4722366482869645213696,1,2,8,16,32,64,128,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,9223372036854775808,18446744073709551616,36893488147419103232,147573952589676412928,2361183241434822606848]
    ⟨W8 g hw,
    fun f => cut360 g (bit hu rfl) f (bit hw rfl),
    fun f => cut361 g (bit hu rfl) f (bit hw rfl),
    fun f => cut362 g (bit hu rfl) f (bit hw rfl),
    fun f => cut367 g (bit hu rfl) f (bit hw rfl),
    fun f => cut368 g (bit hu rfl) f (bit hw rfl),
    fun f => cut369 g (bit hu rfl) f (bit hw rfl),
    fun f => cut370 g (bit hu rfl) f (bit hw rfl),
    fun f => cut371 g (bit hu rfl) f (bit hw rfl),
    fun f => cut372 g (bit hu rfl) f (bit hw rfl),
    fun f => cut373 g (bit hu rfl) f (bit hw rfl),
    fun f => cut374 g (bit hu rfl) f (bit hw rfl),
    fun f => cut375 g (bit hu rfl) f (bit hw rfl),
    fun f => cut376 g (bit hu rfl) f (bit hw rfl),
    fun f => cut377 g (bit hu rfl) f (bit hw rfl),
    fun f => cut378 g (bit hu rfl) f (bit hw rfl),
    fun f => cut379 g (bit hu rfl) f (bit hw rfl),
    fun f => cut380 g (bit hu rfl) f (bit hw rfl),
    fun f => cut381 g (bit hu rfl) f (bit hw rfl),
    fun f => cut382 g (bit hu rfl) f (bit hw rfl),
    fun f => cut383 g (bit hu rfl) f (bit hw rfl),
    fun f => cut384 g (bit hu rfl) f (bit hw rfl),
    fun f => cut385 g (bit hu rfl) f (bit hw rfl),
    fun f => cut386 g (bit hu rfl) f (bit hw rfl),
    fun f => cut387 g (bit hu rfl) f (bit hw rfl),
    fun f => cut388 g (bit hu rfl) f (bit hw rfl),
    fun f => cut389 g (bit hu rfl) f (bit hw rfl),
    fun f => cut390 g (bit hu rfl) f (bit hw rfl),
    fun f => cut391 g (bit hu rfl) f (bit hw rfl),
    fun f => cut392 g (bit hu rfl) f (bit hw rfl),
    fun f => cut393 g (bit hu rfl) f (bit hw rfl),
    fun f => cut394 g (bit hu rfl) f (bit hw rfl),
    fun f => cut395 g (bit hu rfl) f (bit hw rfl),
    fun f => cut396 g (bit hu rfl) f (bit hw rfl),
    fun f => cut397 g (bit hu rfl) f (bit hw rfl),
    fun f => cut398 g (bit hu rfl) f (bit hw rfl),
    fun f => cut399 g (bit hu rfl) f (bit hw rfl),
    fun f => cut400 g (bit hu rfl) f (bit hw rfl),
    fun f => cut401 g (bit hu rfl) f (bit hw rfl),
    fun f => cut402 g (bit hu rfl) f (bit hw rfl),
    fun f => cut403 g (bit hu rfl) f (bit hw rfl),
    fun f => cut404 g (bit hu rfl) f (bit hw rfl),
    fun f => cut405 g (bit hu rfl) f (bit hw rfl),
    fun f => cut406 g (bit hu rfl) f (bit hw rfl),
    fun f => cut407 g (bit hu rfl) f (bit hw rfl),
    fun f => cut408 g (bit hu rfl) f (bit hw rfl),
    fun f => cut409 g (bit hu rfl) f (bit hw rfl),
    fun f => cut410 g (bit hu rfl) f (bit hw rfl),
    fun f => cut411 g (bit hu rfl) f (bit hw rfl),
    fun f => cut412 g (bit hu rfl) f (bit hw rfl),
    fun f => cut413 g (bit hu rfl) f (bit hw rfl),
    fun f => cut414 g (bit hu rfl) f (bit hw rfl),
    fun f => cut415 g (bit hu rfl) f (bit hw rfl),
    fun f => cut416 g (bit hu rfl) f (bit hw rfl),
    fun f => cut417 g (bit hu rfl) f (bit hw rfl),
    fun f => cut418 g (bit hu rfl) f (bit hw rfl),
    fun f => cut419 g (bit hu rfl) f (bit hw rfl),
    fun f => cut422 g (bit hu rfl) f (bit hw rfl),
    fun f => cut423 g (bit hu rfl) f (bit hw rfl),
    fun f => cut424 g (bit hu rfl) f (bit hw rfl),
    fun f => cut426 g (bit hu rfl) f (bit hw rfl),
    fun f => cut429 g (bit hu rfl) f (bit hw rfl),
    fun f => cut430 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked2_9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) (hw : tag w = 9) : False :=
  exhaust v [2071823693306990444672,4722366482869645213696,1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,32768,65536,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,17179869184,34359738368,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,140737488355328,281474976710656,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,2361183241434822606848]
    ⟨W9 g hw,
    fun f => cut431 g (bit hu rfl) f (bit hw rfl),
    fun f => cut432 g (bit hu rfl) f (bit hw rfl),
    fun f => cut434 g (bit hu rfl) f (bit hw rfl),
    fun f => cut438 g (bit hu rfl) f (bit hw rfl),
    fun f => cut443 g (bit hu rfl) f (bit hw rfl),
    fun f => cut444 g (bit hu rfl) f (bit hw rfl),
    fun f => cut445 g (bit hu rfl) f (bit hw rfl),
    fun f => cut446 g (bit hu rfl) f (bit hw rfl),
    fun f => cut447 g (bit hu rfl) f (bit hw rfl),
    fun f => cut448 g (bit hu rfl) f (bit hw rfl),
    fun f => cut449 g (bit hu rfl) f (bit hw rfl),
    fun f => cut450 g (bit hu rfl) f (bit hw rfl),
    fun f => cut451 g (bit hu rfl) f (bit hw rfl),
    fun f => cut452 g (bit hu rfl) f (bit hw rfl),
    fun f => cut453 g (bit hu rfl) f (bit hw rfl),
    fun f => cut454 g (bit hu rfl) f (bit hw rfl),
    fun f => cut455 g (bit hu rfl) f (bit hw rfl),
    fun f => cut456 g (bit hu rfl) f (bit hw rfl),
    fun f => cut457 g (bit hu rfl) f (bit hw rfl),
    fun f => cut458 g (bit hu rfl) f (bit hw rfl),
    fun f => cut459 g (bit hu rfl) f (bit hw rfl),
    fun f => cut460 g (bit hu rfl) f (bit hw rfl),
    fun f => cut461 g (bit hu rfl) f (bit hw rfl),
    fun f => cut462 g (bit hu rfl) f (bit hw rfl),
    fun f => cut463 g (bit hu rfl) f (bit hw rfl),
    fun f => cut464 g (bit hu rfl) f (bit hw rfl),
    fun f => cut465 g (bit hu rfl) f (bit hw rfl),
    fun f => cut466 g (bit hu rfl) f (bit hw rfl),
    fun f => cut467 g (bit hu rfl) f (bit hw rfl),
    fun f => cut468 g (bit hu rfl) f (bit hw rfl),
    fun f => cut469 g (bit hu rfl) f (bit hw rfl),
    fun f => cut470 g (bit hu rfl) f (bit hw rfl),
    fun f => cut471 g (bit hu rfl) f (bit hw rfl),
    fun f => cut472 g (bit hu rfl) f (bit hw rfl),
    fun f => cut473 g (bit hu rfl) f (bit hw rfl),
    fun f => cut474 g (bit hu rfl) f (bit hw rfl),
    fun f => cut475 g (bit hu rfl) f (bit hw rfl),
    fun f => cut476 g (bit hu rfl) f (bit hw rfl),
    fun f => cut477 g (bit hu rfl) f (bit hw rfl),
    fun f => cut478 g (bit hu rfl) f (bit hw rfl),
    fun f => cut479 g (bit hu rfl) f (bit hw rfl),
    fun f => cut480 g (bit hu rfl) f (bit hw rfl),
    fun f => cut481 g (bit hu rfl) f (bit hw rfl),
    fun f => cut482 g (bit hu rfl) f (bit hw rfl),
    fun f => cut483 g (bit hu rfl) f (bit hw rfl),
    fun f => cut484 g (bit hu rfl) f (bit hw rfl),
    fun f => cut485 g (bit hu rfl) f (bit hw rfl),
    fun f => cut490 g (bit hu rfl) f (bit hw rfl),
    fun f => cut491 g (bit hu rfl) f (bit hw rfl),
    fun f => cut494 g (bit hu rfl) f (bit hw rfl),
    fun f => cut495 g (bit hu rfl) f (bit hw rfl),
    fun f => cut499 g (bit hu rfl) f (bit hw rfl),
    fun f => cut502 g (bit hu rfl) f (bit hw rfl),
    fun f => cut504 g (bit hu rfl) f (bit hw rfl),
    fun f => cut507 g (bit hu rfl) f (bit hw rfl),
    fun f => cut510 g (bit hu rfl) f (bit hw rfl),
    fun f => cut513 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked2_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) (hw : tag w = 10) : False :=
  exhaust v [1511191932532168851974,4722366482869645213696,1,8,16,32,64,128,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,2361183241434822606848]
    ⟨W10 g hw,
    fun f => cut514 g (bit hu rfl) f (bit hw rfl),
    fun f => cut515 g (bit hu rfl) f (bit hw rfl),
    fun f => cut516 g (bit hu rfl) f (bit hw rfl),
    fun f => cut517 g (bit hu rfl) f (bit hw rfl),
    fun f => cut518 g (bit hu rfl) f (bit hw rfl),
    fun f => cut519 g (bit hu rfl) f (bit hw rfl),
    fun f => cut520 g (bit hu rfl) f (bit hw rfl),
    fun f => cut521 g (bit hu rfl) f (bit hw rfl),
    fun f => cut522 g (bit hu rfl) f (bit hw rfl),
    fun f => cut523 g (bit hu rfl) f (bit hw rfl),
    fun f => cut524 g (bit hu rfl) f (bit hw rfl),
    fun f => cut525 g (bit hu rfl) f (bit hw rfl),
    fun f => cut526 g (bit hu rfl) f (bit hw rfl),
    fun f => cut527 g (bit hu rfl) f (bit hw rfl),
    fun f => cut528 g (bit hu rfl) f (bit hw rfl),
    fun f => cut529 g (bit hu rfl) f (bit hw rfl),
    fun f => cut530 g (bit hu rfl) f (bit hw rfl),
    fun f => cut531 g (bit hu rfl) f (bit hw rfl),
    fun f => cut532 g (bit hu rfl) f (bit hw rfl),
    fun f => cut533 g (bit hu rfl) f (bit hw rfl),
    fun f => cut534 g (bit hu rfl) f (bit hw rfl),
    fun f => cut535 g (bit hu rfl) f (bit hw rfl),
    fun f => cut536 g (bit hu rfl) f (bit hw rfl),
    fun f => cut537 g (bit hu rfl) f (bit hw rfl),
    fun f => cut538 g (bit hu rfl) f (bit hw rfl),
    fun f => cut539 g (bit hu rfl) f (bit hw rfl),
    fun f => cut540 g (bit hu rfl) f (bit hw rfl),
    fun f => cut541 g (bit hu rfl) f (bit hw rfl),
    fun f => cut542 g (bit hu rfl) f (bit hw rfl),
    fun f => cut543 g (bit hu rfl) f (bit hw rfl),
    fun f => cut544 g (bit hu rfl) f (bit hw rfl),
    fun f => cut545 g (bit hu rfl) f (bit hw rfl),
    fun f => cut546 g (bit hu rfl) f (bit hw rfl),
    fun f => cut547 g (bit hu rfl) f (bit hw rfl),
    fun f => cut548 g (bit hu rfl) f (bit hw rfl),
    fun f => cut549 g (bit hu rfl) f (bit hw rfl),
    fun f => cut550 g (bit hu rfl) f (bit hw rfl),
    fun f => cut551 g (bit hu rfl) f (bit hw rfl),
    fun f => cut552 g (bit hu rfl) f (bit hw rfl),
    fun f => cut553 g (bit hu rfl) f (bit hw rfl),
    fun f => cut554 g (bit hu rfl) f (bit hw rfl),
    fun f => cut555 g (bit hu rfl) f (bit hw rfl),
    fun f => cut556 g (bit hu rfl) f (bit hw rfl),
    fun f => cut557 g (bit hu rfl) f (bit hw rfl),
    fun f => cut558 g (bit hu rfl) f (bit hw rfl),
    fun f => cut559 g (bit hu rfl) f (bit hw rfl),
    fun f => cut560 g (bit hu rfl) f (bit hw rfl),
    fun f => cut561 g (bit hu rfl) f (bit hw rfl),
    fun f => cut562 g (bit hu rfl) f (bit hw rfl),
    fun f => cut563 g (bit hu rfl) f (bit hw rfl),
    fun f => cut564 g (bit hu rfl) f (bit hw rfl),
    fun f => cut565 g (bit hu rfl) f (bit hw rfl),
    fun f => cut566 g (bit hu rfl) f (bit hw rfl),
    fun f => cut567 g (bit hu rfl) f (bit hw rfl),
    fun f => cut568 g (bit hu rfl) f (bit hw rfl),
    fun f => cut571 g (bit hu rfl) f (bit hw rfl),
    fun f => cut572 g (bit hu rfl) f (bit hw rfl),
    fun f => cut575 g (bit hu rfl) f (bit hw rfl),
    fun f => cut578 g (bit hu rfl) f (bit hw rfl),
    fun f => cut580 g (bit hu rfl) f (bit hw rfl),
    fun f => cut583 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked2_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) (hw : tag w = 11) : False :=
  exhaust v [2081892897571534344204,4722366482869645213696,1,2,16,32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,140737488355328,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,2305843009213693952,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,2361183241434822606848]
    ⟨W11 g hw,
    fun f => cut584 g (bit hu rfl) f (bit hw rfl),
    fun f => cut585 g (bit hu rfl) f (bit hw rfl),
    fun f => cut588 g (bit hu rfl) f (bit hw rfl),
    fun f => cut593 g (bit hu rfl) f (bit hw rfl),
    fun f => cut594 g (bit hu rfl) f (bit hw rfl),
    fun f => cut595 g (bit hu rfl) f (bit hw rfl),
    fun f => cut596 g (bit hu rfl) f (bit hw rfl),
    fun f => cut597 g (bit hu rfl) f (bit hw rfl),
    fun f => cut598 g (bit hu rfl) f (bit hw rfl),
    fun f => cut599 g (bit hu rfl) f (bit hw rfl),
    fun f => cut600 g (bit hu rfl) f (bit hw rfl),
    fun f => cut601 g (bit hu rfl) f (bit hw rfl),
    fun f => cut602 g (bit hu rfl) f (bit hw rfl),
    fun f => cut603 g (bit hu rfl) f (bit hw rfl),
    fun f => cut604 g (bit hu rfl) f (bit hw rfl),
    fun f => cut605 g (bit hu rfl) f (bit hw rfl),
    fun f => cut606 g (bit hu rfl) f (bit hw rfl),
    fun f => cut607 g (bit hu rfl) f (bit hw rfl),
    fun f => cut608 g (bit hu rfl) f (bit hw rfl),
    fun f => cut609 g (bit hu rfl) f (bit hw rfl),
    fun f => cut610 g (bit hu rfl) f (bit hw rfl),
    fun f => cut611 g (bit hu rfl) f (bit hw rfl),
    fun f => cut612 g (bit hu rfl) f (bit hw rfl),
    fun f => cut613 g (bit hu rfl) f (bit hw rfl),
    fun f => cut614 g (bit hu rfl) f (bit hw rfl),
    fun f => cut615 g (bit hu rfl) f (bit hw rfl),
    fun f => cut616 g (bit hu rfl) f (bit hw rfl),
    fun f => cut617 g (bit hu rfl) f (bit hw rfl),
    fun f => cut618 g (bit hu rfl) f (bit hw rfl),
    fun f => cut619 g (bit hu rfl) f (bit hw rfl),
    fun f => cut620 g (bit hu rfl) f (bit hw rfl),
    fun f => cut621 g (bit hu rfl) f (bit hw rfl),
    fun f => cut622 g (bit hu rfl) f (bit hw rfl),
    fun f => cut623 g (bit hu rfl) f (bit hw rfl),
    fun f => cut624 g (bit hu rfl) f (bit hw rfl),
    fun f => cut625 g (bit hu rfl) f (bit hw rfl),
    fun f => cut626 g (bit hu rfl) f (bit hw rfl),
    fun f => cut627 g (bit hu rfl) f (bit hw rfl),
    fun f => cut628 g (bit hu rfl) f (bit hw rfl),
    fun f => cut629 g (bit hu rfl) f (bit hw rfl),
    fun f => cut630 g (bit hu rfl) f (bit hw rfl),
    fun f => cut631 g (bit hu rfl) f (bit hw rfl),
    fun f => cut632 g (bit hu rfl) f (bit hw rfl),
    fun f => cut633 g (bit hu rfl) f (bit hw rfl),
    fun f => cut634 g (bit hu rfl) f (bit hw rfl),
    fun f => cut635 g (bit hu rfl) f (bit hw rfl),
    fun f => cut636 g (bit hu rfl) f (bit hw rfl),
    fun f => cut637 g (bit hu rfl) f (bit hw rfl),
    fun f => cut638 g (bit hu rfl) f (bit hw rfl),
    fun f => cut639 g (bit hu rfl) f (bit hw rfl),
    fun f => cut641 g (bit hu rfl) f (bit hw rfl),
    fun f => cut644 g (bit hu rfl) f (bit hw rfl),
    fun f => cut648 g (bit hu rfl) f (bit hw rfl),
    fun f => cut650 g (bit hu rfl) f (bit hw rfl),
    fun f => cut653 g (bit hu rfl) f (bit hw rfl),
    fun f => cut656 g (bit hu rfl) f (bit hw rfl),
    fun f => cut658 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row2 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) : False := by
  have hw := L2 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw
  · exact blocked2_1 g hu hw
  · exact blocked2_8 g hu hw
  · exact blocked2_9 g hu hw
  · exact blocked2_10 g hu hw
  · exact blocked2_11 g hu hw

theorem blocked3_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 1) : False :=
  exhaust v [1512344889221147787783,7950618647809738407928,7083693593201939051992,7268233073940886450408]
    ⟨W1 g hw,
    fun f => prev002 g (bit hu rfl) f (bit hw rfl),
    fun f => prev020 g (bit hu rfl) f (bit hw rfl),
    fun f => prev030 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_8 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 8) : False :=
  exhaust v [2147604603075148382724,2,7950618647809738407929,7240419018564106711496,7951771569314345252313,7950690705403776333273,4907049828080905351392]
    ⟨W8 g hw,
    fun f => cut363 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev057 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),
    fun f => prev043 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 9) : False :=
  exhaust v [2071823693306990444672,2,4,72057594037927936,2305843009213693952,7950618647809738407929,7130026734992865882560,7083765633203790934248,7084198119505506859496]
    ⟨W9 g hw,
    fun f => cut435 g (bit hu rfl) f (bit hw rfl),
    fun f => cut439 g (bit hu rfl) f (bit hw rfl),
    fun f => cut486 g (bit hu rfl) f (bit hw rfl),
    fun f => cut496 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev027 g (bit hu rfl) f (bit hw rfl),
    fun f => prev034 g (bit hu rfl) f (bit hw rfl),
    fun f => prev036 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 10) : False :=
  exhaust v [1511191932532168851974,7950618647809738407929,7951771569314345252313,7950618682994110494169,7950690705403776333273,7268233073940886450408]
    ⟨W10 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),
    fun f => prev023 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 11) : False :=
  exhaust v [2081892897571534344204,2,2305843009213693952,7950618647809738407929,7268233073940886450408,7784669840515111318992]
    ⟨W11 g hw,
    fun f => cut589 g (bit hu rfl) f (bit hw rfl),
    fun f => cut645 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev037 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_13 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 13) : False :=
  exhaust v [1482657125293149388806,7950618647809738407929,7130026734992865882560,7951771569314345252313,7950618682994110494169,7950690705403776333273,7268233073940886450408,7268665560242602375656]
    ⟨W13 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev027 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked3_44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) (hw : tag w = 44) : False :=
  exhaust v [1482657125293149388806,7950618647809738407929,7296047299714856513984,7951771569314345252313,7950618682994110494169,7950690705403776333273,7803188642182858797248,7287112158054153449920]
    ⟨W44 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev052 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),
    fun f => prev050 g (bit hu rfl) f (bit hw rfl),
    fun f => prev054 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row3 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) : False := by
  have hw := L3 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw
  · exact blocked3_1 g hu hw
  · exact blocked3_8 g hu hw
  · exact blocked3_9 g hu hw
  · exact blocked3_10 g hu hw
  · exact blocked3_11 g hu hw
  · exact blocked3_13 g hu hw
  · exact blocked3_44 g hu hw

theorem blocked9_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 1) : False :=
  exhaust v [4152895387556644913156,1512344889221147787783,7950618647809738407928,7268233073940886450408]
    ⟨U9 g hu,
    W1 g hw,
    fun f => prev002 g (bit hu rfl) f (bit hw rfl),
    fun f => prev030 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_8 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 8) : False :=
  exhaust v [4152895387556644913156,2147604603075148382724,2,7950618647809738407929,7240419011939924963776,4723591185990871414224,4907049828080905351392]
    ⟨U9 g hu,
    W8 g hw,
    fun f => cut364 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev012 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev042 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 10) : False :=
  exhaust v [4152895387556644913156,1511191932532168851974,7950618647809738407929,4723591185990871414224,4870012416060433626576,7268233073940886450408]
    ⟨U9 g hu,
    W10 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev021 g (bit hu rfl) f (bit hw rfl),
    fun f => prev023 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 11) : False :=
  exhaust v [4152895387556644913156,2081892897571534344204,2,7950618647809738407929,7268233073940886450408]
    ⟨U9 g hu,
    W11 g hw,
    fun f => cut590 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_13 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 13) : False :=
  exhaust v [4152895387556644913156,1482657125293149388806,7950618647809738407929,7240419011939924963776,7268233073940886450408,4723591185990871414224,7268665560242602375656,7240707066394216231360]
    ⟨U9 g hu,
    W13 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev012 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),
    fun f => prev015 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 44) : False :=
  exhaust v [4152895387556644913156,1482657125293149388806,7950618647809738407929,7240707065294704603584,4723591185990871414224,4870012416060433626576,7268233064045281800416,7268665413980443900384]
    ⟨U9 g hu,
    W44 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev035 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev021 g (bit hu rfl) f (bit hw rfl),
    fun f => prev038 g (bit hu rfl) f (bit hw rfl),
    fun f => prev046 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_49 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 49) : False :=
  exhaust v [4152895387556644913156,2,4611686018427387904,295147905179352825856,7950618647809738407929,7240419011939924963776,7268233073940886450408,4723591185990871414224,7268665560242602375656,7240707066394216231360]
    ⟨U9 g hu,
    fun f => cut668 g (bit hu rfl) f (bit hw rfl),
    fun f => cut669 g (bit hu rfl) f (bit hw rfl),
    fun f => cut670 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev012 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),
    fun f => prev015 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_53 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 53) : False :=
  exhaust v [4152895387556644913156,2,4611686018427387904,295147905179352825856,7950618647809738407929,7240419011939924963776,7268233073940886450408,4723591185990871414224,7268665560242602375656,7240707066394216231360]
    ⟨U9 g hu,
    fun f => cut671 g (bit hu rfl) f (bit hw rfl),
    fun f => cut672 g (bit hu rfl) f (bit hw rfl),
    fun f => cut673 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev012 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),
    fun f => prev015 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_66 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 66) : False :=
  exhaust v [4152895387556644913156,2,4611686018427387904,295147905179352825856,7950618647809738407929,7240707066394216231360,7268233073940886450408,4723591185990871414224,7268665560242602375656,4906905744778666701008]
    ⟨U9 g hu,
    fun f => cut676 g (bit hu rfl) f (bit hw rfl),
    fun f => cut677 g (bit hu rfl) f (bit hw rfl),
    fun f => cut678 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev015 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),
    fun f => prev032 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked9_69 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) (hw : tag w = 69) : False :=
  exhaust v [4152895387556644913156,2,4611686018427387904,295147905179352825856,7950618647809738407929,7240707066394216231360,7268233073940886450408,4723591185990871414224,7268665560242602375656,4906905744778666701008]
    ⟨U9 g hu,
    fun f => cut680 g (bit hu rfl) f (bit hw rfl),
    fun f => cut681 g (bit hu rfl) f (bit hw rfl),
    fun f => cut682 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev015 g (bit hu rfl) f (bit hw rfl),
    fun f => prev009 g (bit hu rfl) f (bit hw rfl),
    fun f => prev010 g (bit hu rfl) f (bit hw rfl),
    fun f => prev013 g (bit hu rfl) f (bit hw rfl),
    fun f => prev032 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) : False := by
  have hw := L9 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw
  · exact blocked9_1 g hu hw
  · exact blocked9_8 g hu hw
  · exact blocked9_10 g hu hw
  · exact blocked9_11 g hu hw
  · exact blocked9_13 g hu hw
  · exact blocked9_44 g hu hw
  · exact blocked9_49 g hu hw
  · exact blocked9_53 g hu hw
  · exact blocked9_66 g hu hw
  · exact blocked9_69 g hu hw

theorem blocked44_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 1) : False :=
  exhaust v [1492889303646535155714,1512344889221147787783,7950618647809738407928,7083693593201939051992]
    ⟨U44 g hu,
    W1 g hw,
    fun f => prev002 g (bit hu rfl) f (bit hw rfl),
    fun f => prev020 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 9) : False :=
  exhaust v [1492889303646535155714,2071823693306990444672,4,72057594037927936,7950618647809738407929]
    ⟨U44 g hu,
    W9 g hw,
    fun f => cut440 g (bit hu rfl) f (bit hw rfl),
    fun f => cut487 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 10) : False :=
  exhaust v [1492889303646535155714,1511191932532168851974,7950618647809738407929,7951771569314345252313,7950618682994110494169,7950690705403776333273]
    ⟨U44 g hu,
    W10 g hw,
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 11) : False :=
  exhaust v [1492889303646535155714,2081892897571534344204,72057594037927936,7950618647809738407929]
    ⟨U44 g hu,
    W11 g hw,
    fun f => cut640 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_64 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 64) : False :=
  exhaust v [1492889303646535155714,4,7950618647809738407929,7951771569314345252313,7950618682994110494169,7950690705403776333273]
    ⟨U44 g hu,
    fun f => cut674 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_65 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 65) : False :=
  exhaust v [1492889303646535155714,4,7950618647809738407929,7951771569314345252313,7950618682994110494169,7950690705403776333273]
    ⟨U44 g hu,
    fun f => cut675 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked44_67 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) (hw : tag w = 67) : False :=
  exhaust v [1492889303646535155714,4,7950618647809738407929,7951771569314345252313,7950618682994110494169,7950690705403776333273]
    ⟨U44 g hu,
    fun f => cut679 g (bit hu rfl) f (bit hw rfl),
    fun f => prev000 g (bit hu rfl) f (bit hw rfl),
    fun f => prev006 g (bit hu rfl) f (bit hw rfl),
    fun f => prev007 g (bit hu rfl) f (bit hw rfl),
    fun f => prev008 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) : False := by
  have hw := L44 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw
  · exact blocked44_1 g hu hw
  · exact blocked44_9 g hu hw
  · exact blocked44_10 g hu hw
  · exact blocked44_11 g hu hw
  · exact blocked44_64 g hu hw
  · exact blocked44_65 g hu hw
  · exact blocked44_67 g hu hw

theorem blocked45_13 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 45) (hw : tag w = 13) : False :=
  exhaust v [1482657125293149388806,7757216078587557310921,7673917480079913385969,7673917466886042286545,7692436113522381813200,7822067875829707176416,7710954925085733941472,4723591200257410594256,7673917462504907209456,7673917462488801082096]
    ⟨W13 g hw,
    fun f => prev019 g (bit hu rfl) f (bit hw rfl),
    fun f => prev003 g (bit hu rfl) f (bit hw rfl),
    fun f => prev024 g (bit hu rfl) f (bit hw rfl),
    fun f => prev028 g (bit hu rfl) f (bit hw rfl),
    fun f => prev029 g (bit hu rfl) f (bit hw rfl),
    fun f => prev040 g (bit hu rfl) f (bit hw rfl),
    fun f => prev031 g (bit hu rfl) f (bit hw rfl),
    fun f => prev044 g (bit hu rfl) f (bit hw rfl),
    fun f => prev045 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked45_44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 45) (hw : tag w = 44) : False :=
  exhaust v [1482657125293149388806,8,268435456,1073741824,8589934592,17179869184,4398046511104,144115188075855872,288230376151711744,576460752303423488,7673917480079913385969,7747704493758146934225,7710810801101565063392,4723591200257410594256,4740885022826513298640,4722510336346841675216,4731661641993565499840,4870012212650782488800]
    ⟨W44 g hw,
    fun f => cut659 g (bit hu rfl) f (bit hw rfl),
    fun f => cut660 g (bit hu rfl) f (bit hw rfl),
    fun f => cut661 g (bit hu rfl) f (bit hw rfl),
    fun f => cut662 g (bit hu rfl) f (bit hw rfl),
    fun f => cut663 g (bit hu rfl) f (bit hw rfl),
    fun f => cut664 g (bit hu rfl) f (bit hw rfl),
    fun f => cut665 g (bit hu rfl) f (bit hw rfl),
    fun f => cut666 g (bit hu rfl) f (bit hw rfl),
    fun f => cut667 g (bit hu rfl) f (bit hw rfl),
    fun f => prev003 g (bit hu rfl) f (bit hw rfl),
    fun f => prev011 g (bit hu rfl) f (bit hw rfl),
    fun f => prev026 g (bit hu rfl) f (bit hw rfl),
    fun f => prev031 g (bit hu rfl) f (bit hw rfl),
    fun f => prev047 g (bit hu rfl) f (bit hw rfl),
    fun f => prev049 g (bit hu rfl) f (bit hw rfl),
    fun f => prev053 g (bit hu rfl) f (bit hw rfl),
    fun f => prev055 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row45 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 45) : False := by
  have hw := L45 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw
  · exact blocked45_13 g hu hw
  · exact blocked45_44 g hu hw


end LC18PivotSeal
