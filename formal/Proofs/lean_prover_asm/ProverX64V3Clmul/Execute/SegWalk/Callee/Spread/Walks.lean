module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.States
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Execute.Links.Env
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.States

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

theorem ent_walk : chk (run code (jumpTable code) cuts 0 entS) entE = true := by heavy_decide

theorem null_walk : chk (run code (jumpTable code) cuts 13 nullS) nullE = true := by heavy_decide

theorem alloc_walk : chk (run code (jumpTable code) cuts 13 allocS) allocE = true := by heavy_decide

theorem head_walk : chk (run code (jumpTable code) cuts 29 plainS) headE = true := by heavy_decide

theorem pop_walk : chk (run code (jumpTable code) cuts 34 popS) popE = true := by heavy_decide

theorem grp_walk : chk (run code (jumpTable code) cuts 49 grpS) grpE = true := by heavy_decide

theorem bit_walk : chk (run code (jumpTable code) cuts 56 plainS) bitE = true := by heavy_decide

theorem cmp_walk : chk (run code (jumpTable code) cuts 64 cmpS) cmpE = true := by heavy_decide

theorem erase_walk : chk (run code (jumpTable code) cuts 83 eraseS) eraseE = true := by heavy_decide

theorem set_walk : chk (run code (jumpTable code) cuts 100 setS) setE = true := by heavy_decide

theorem mirror_walk : chk (run code (jumpTable code) cuts 102 mirrorS) mirrorE = true := by heavy_decide

theorem miss_walk : chk (run code (jumpTable code) cuts 114 missS) missE = true := by heavy_decide

theorem elem_walk : chk (run code (jumpTable code) cuts 140 elemS) elemE = true := by heavy_decide

theorem own_walk : chk (run code (jumpTable code) cuts 160 plainS) ownE = true := by heavy_decide

theorem pg_walk : chk (run code (jumpTable code) cuts 168 pgS) pgE = true := by heavy_decide

theorem over_walk : chk (run code (jumpTable code) cuts 171 plainS) overE = true := by heavy_decide

theorem cell_walk : chk (run code (jumpTable code) cuts 175 cellS) cellE = true := by heavy_decide

theorem ab_walk : chk (run code (jumpTable code) cuts 134 plainS) abE = true := by heavy_decide

theorem ev_walk : chk (run code (jumpTable code) cuts 204 plainS) evE = true := by heavy_decide

theorem event_walk : chk (run code (jumpTable code) cuts 209 eventS) eventE = true := by heavy_decide

theorem link_walk : chk (run code (jumpTable code) cuts 222 plainS) linkE = true := by heavy_decide

theorem grew_walk : chk (run code (jumpTable code) cuts 230 plainS) grewE = true := by heavy_decide

theorem push_walk : chk (run code (jumpTable code) cuts 232 pushS) pushE = true := by heavy_decide

theorem next_walk : chk (run code (jumpTable code) cuts 136 plainS) nextE = true := by heavy_decide

theorem free_walk : chk (run code (jumpTable code) cuts 241 freeS) freeE = true := by heavy_decide

theorem freed_walk : chk (run code (jumpTable code) cuts 246 plainS) freedE = true := by heavy_decide

theorem fin_walk : chk (run code (jumpTable code) cuts 247 freeS) finE = true := by heavy_decide

#guard_axioms cell_walk

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
