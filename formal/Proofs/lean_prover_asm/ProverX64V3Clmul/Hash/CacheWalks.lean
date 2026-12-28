module

public import ProverX64V3Clmul.Hash.Walks
public meta import ProverX64V3Clmul.Hash.Walks
public import ProverX64V3Clmul.Hash.Cache
public meta import ProverX64V3Clmul.Hash.Cache
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The cache's `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), and with their checks the
`Walks` the proof takes (`cache_walks`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

set_option Elab.async false

sym_walk cache.wEntry := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.entry.i cache.entry.S
sym_walk cache.w33 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c33.i cache.c33.S
sym_walk cache.w42 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c42.i cache.c42.S
sym_walk cache.w54 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c54.i cache.c54.S
sym_walk cache.w61 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c61.i cache.c61.S
sym_walk cache.w73 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c73.i cache.c73.S
sym_walk cache.w103 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c103.i cache.c103.S
sym_walk cache.w77 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c77.i cache.c77.S
sym_walk cache.w83 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c83.i cache.c83.S
sym_walk cache.w90 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c90.i cache.c90.S
sym_walk cache.w131 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c131.i cache.c131.S
sym_walk cache.w150 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c150.i cache.c150.S
sym_walk cache.w161 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c161.i cache.c161.S
sym_walk cache.w173 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c173.i cache.c173.S
sym_walk cache.w178 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c178.i cache.c178.S
sym_walk cache.w188 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c188.i cache.c188.S
sym_walk cache.w264 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c264.i cache.c264.S
sym_walk cache.w193 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c193.i cache.c193.S
sym_walk cache.w199 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c199.i cache.c199.S
sym_walk cache.w239 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c239.i cache.c239.S
sym_walk cache.w204 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c204.i cache.c204.S
sym_walk cache.w210 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c210.i cache.c210.S
sym_walk cache.w254 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c254.i cache.c254.S
sym_walk cache.w259 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c259.i cache.c259.S
sym_walk cache.w228 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c228.i cache.c228.S
sym_walk cache.w280 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c280.i cache.c280.S
sym_walk cache.w284 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt cache.cuts cache.c284.i cache.c284.S

end

public section

/-- **The copy's walks.** -/
theorem cache_walks : Walks cache ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code cacheJt where
  wE := ⟨cache.wEntry.S0, cache.wEntry.S1, cache.wEntry.S2, cache.wEntry.S3, cache.wEntry.S4,
    cache.wEntry.trans (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
  w33 := ⟨_, _, cache.w33, by decide +kernel, by decide +kernel⟩
  w42 := ⟨_, cache.w42, by decide +kernel, by decide +kernel⟩
  w54 := ⟨_, cache.w54, by decide +kernel, by decide +kernel⟩
  w61 := ⟨_, cache.w61, by decide +kernel⟩
  w73 := ⟨_, _, cache.w73, by decide +kernel, by decide +kernel⟩
  w103 := ⟨_, cache.w103, by decide +kernel, by decide +kernel⟩
  w77 := ⟨_, _, cache.w77, by decide +kernel, by decide +kernel⟩
  w83 := ⟨_, cache.w83, by decide +kernel, by decide +kernel⟩
  w90 := ⟨_, _, _, cache.w90, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w131 := ⟨_, _, _, cache.w131, by decide +kernel, by decide +kernel⟩
  w150 := ⟨_, cache.w150, by decide +kernel⟩
  w161 := ⟨_, _, cache.w161, by decide +kernel, by decide +kernel⟩
  w173 := ⟨_, cache.w173, by decide +kernel⟩
  w178 := ⟨_, cache.w178, by decide +kernel⟩
  w188 := ⟨_, cache.w188, by decide +kernel⟩
  w264 := ⟨_, _, cache.w264, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w193 := ⟨_, cache.w193, by decide +kernel⟩
  w199 := ⟨_, _, cache.w199, by decide +kernel, by decide +kernel⟩
  w239 := ⟨_, cache.w239, by decide +kernel, by decide +kernel⟩
  w204 := ⟨_, _, cache.w204, by decide +kernel, by decide +kernel⟩
  w210 := ⟨_, _, cache.w210, by decide +kernel, by decide +kernel⟩
  w254 := ⟨_, cache.w254, by decide +kernel⟩
  w259 := ⟨_, cache.w259, by decide +kernel⟩
  w228 := ⟨_, _, cache.w228, by decide +kernel, by decide +kernel⟩
  w280 := ⟨_, cache.w280, by decide +kernel⟩
  w284 := ⟨_, cache.w284, by decide +kernel⟩

end

end ProverX64V3Clmul.Hash
