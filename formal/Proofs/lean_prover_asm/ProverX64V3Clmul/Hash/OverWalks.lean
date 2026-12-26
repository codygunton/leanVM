module

public import ProverX64V3Clmul.Hash.Walks
public meta import ProverX64V3Clmul.Hash.Walks
public import ProverX64V3Clmul.Hash.Over
public meta import ProverX64V3Clmul.Hash.Over
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), and with their checks the
`Walks` the proof takes (`over_walks`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

set_option Elab.async false

sym_walk over.wEntry := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.entry.i over.entry.S
sym_walk over.w33 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c33.i over.c33.S
sym_walk over.w42 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c42.i over.c42.S
sym_walk over.w54 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c54.i over.c54.S
sym_walk over.w61 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c61.i over.c61.S
sym_walk over.w73 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c73.i over.c73.S
sym_walk over.w103 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c103.i over.c103.S
sym_walk over.w77 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c77.i over.c77.S
sym_walk over.w83 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c83.i over.c83.S
sym_walk over.w90 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c90.i over.c90.S
sym_walk over.w131 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c131.i over.c131.S
sym_walk over.w150 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c150.i over.c150.S
sym_walk over.w161 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c161.i over.c161.S
sym_walk over.w173 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c173.i over.c173.S
sym_walk over.w178 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c178.i over.c178.S
sym_walk over.w188 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c188.i over.c188.S
sym_walk over.w264 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c264.i over.c264.S
sym_walk over.w193 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c193.i over.c193.S
sym_walk over.w199 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c199.i over.c199.S
sym_walk over.w239 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c239.i over.c239.S
sym_walk over.w204 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c204.i over.c204.S
sym_walk over.w210 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c210.i over.c210.S
sym_walk over.w254 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c254.i over.c254.S
sym_walk over.w259 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c259.i over.c259.S
sym_walk over.w228 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c228.i over.c228.S
sym_walk over.w280 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c280.i over.c280.S
sym_walk over.w284 := run ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt over.cuts over.c284.i over.c284.S

end

public section

/-- **The copy's walks.** -/
theorem over_walks : Walks over ProverX64V3Clmul.Execute.SegmentsOverClosure0.code overJt where
  wE := ⟨over.wEntry.S0, over.wEntry.S1, over.wEntry.S2, over.wEntry.S3, over.wEntry.S4,
    over.wEntry.trans (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
  w33 := ⟨_, _, over.w33, by decide +kernel, by decide +kernel⟩
  w42 := ⟨_, over.w42, by decide +kernel, by decide +kernel⟩
  w54 := ⟨_, over.w54, by decide +kernel, by decide +kernel⟩
  w61 := ⟨_, over.w61, by decide +kernel⟩
  w73 := ⟨_, _, over.w73, by decide +kernel, by decide +kernel⟩
  w103 := ⟨_, over.w103, by decide +kernel, by decide +kernel⟩
  w77 := ⟨_, _, over.w77, by decide +kernel, by decide +kernel⟩
  w83 := ⟨_, over.w83, by decide +kernel, by decide +kernel⟩
  w90 := ⟨_, _, _, over.w90, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w131 := ⟨_, _, _, over.w131, by decide +kernel, by decide +kernel⟩
  w150 := ⟨_, over.w150, by decide +kernel⟩
  w161 := ⟨_, _, over.w161, by decide +kernel, by decide +kernel⟩
  w173 := ⟨_, over.w173, by decide +kernel⟩
  w178 := ⟨_, over.w178, by decide +kernel⟩
  w188 := ⟨_, over.w188, by decide +kernel⟩
  w264 := ⟨_, _, over.w264, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w193 := ⟨_, over.w193, by decide +kernel⟩
  w199 := ⟨_, _, over.w199, by decide +kernel, by decide +kernel⟩
  w239 := ⟨_, over.w239, by decide +kernel, by decide +kernel⟩
  w204 := ⟨_, _, over.w204, by decide +kernel, by decide +kernel⟩
  w210 := ⟨_, _, over.w210, by decide +kernel, by decide +kernel⟩
  w254 := ⟨_, over.w254, by decide +kernel⟩
  w259 := ⟨_, over.w259, by decide +kernel⟩
  w228 := ⟨_, _, over.w228, by decide +kernel, by decide +kernel⟩
  w280 := ⟨_, over.w280, by decide +kernel⟩
  w284 := ⟨_, over.w284, by decide +kernel⟩

end

end ProverX64V3Clmul.Hash
