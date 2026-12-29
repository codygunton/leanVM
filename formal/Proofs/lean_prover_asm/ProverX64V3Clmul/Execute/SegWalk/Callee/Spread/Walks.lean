module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.States
import ProverAsm.Heavy

/-!
# `Segment::spread` (x86-64): the walks

Each walk's leaves are the ones `Spread.States` expects, decided in the kernel by running them.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.Links (chk)

public section

set_option Elab.async false

theorem ent_walk : chk (run code (jumpTable code) cuts 0 entS) entE = true := by decide +kernel

theorem null_walk : chk (run code (jumpTable code) cuts 13 nullS) nullE = true := by decide +kernel

theorem alloc_walk : chk (run code (jumpTable code) cuts 13 allocS) allocE = true := by decide +kernel

theorem head_walk : chk (run code (jumpTable code) cuts 29 plainS) headE = true := by decide +kernel

theorem pop_walk : chk (run code (jumpTable code) cuts 34 popS) popE = true := by decide +kernel

theorem grp_walk : chk (run code (jumpTable code) cuts 49 grpS) grpE = true := by decide +kernel

theorem bit_walk : chk (run code (jumpTable code) cuts 56 plainS) bitE = true := by decide +kernel

theorem cmp_walk : chk (run code (jumpTable code) cuts 64 cmpS) cmpE = true := by decide +kernel

theorem erase_walk : chk (run code (jumpTable code) cuts 83 eraseS) eraseE = true := by decide +kernel

theorem set_walk : chk (run code (jumpTable code) cuts 100 setS) setE = true := by decide +kernel

theorem mirror_walk : chk (run code (jumpTable code) cuts 102 mirrorS) mirrorE = true := by decide +kernel

theorem miss_walk : chk (run code (jumpTable code) cuts 114 missS) missE = true := by decide +kernel

theorem elem_walk : chk (run code (jumpTable code) cuts 140 elemS) elemE = true := by decide +kernel

theorem own_walk : chk (run code (jumpTable code) cuts 160 plainS) ownE = true := by decide +kernel

theorem pg_walk : chk (run code (jumpTable code) cuts 168 pgS) pgE = true := by decide +kernel

theorem over_walk : chk (run code (jumpTable code) cuts 171 plainS) overE = true := by decide +kernel

theorem cell_walk : chk (run code (jumpTable code) cuts 175 cellS) cellE = true := by decide +kernel

theorem ab_walk : chk (run code (jumpTable code) cuts 134 plainS) abE = true := by decide +kernel

theorem ev_walk : chk (run code (jumpTable code) cuts 204 plainS) evE = true := by decide +kernel

theorem event_walk : chk (run code (jumpTable code) cuts 209 eventS) eventE = true := by decide +kernel

theorem link_walk : chk (run code (jumpTable code) cuts 222 plainS) linkE = true := by decide +kernel

theorem grew_walk : chk (run code (jumpTable code) cuts 230 plainS) grewE = true := by decide +kernel

theorem push_walk : chk (run code (jumpTable code) cuts 232 pushS) pushE = true := by decide +kernel

theorem next_walk : chk (run code (jumpTable code) cuts 136 plainS) nextE = true := by decide +kernel

theorem free_walk : chk (run code (jumpTable code) cuts 241 freeS) freeE = true := by decide +kernel

theorem freed_walk : chk (run code (jumpTable code) cuts 246 plainS) freedE = true := by decide +kernel

theorem fin_walk : chk (run code (jumpTable code) cuts 247 freeS) finE = true := by decide +kernel

#guard_axioms cell_walk

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
