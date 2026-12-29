module

public import ProverX64V3Clmul.Hash.Walks
public meta import ProverX64V3Clmul.Hash.Walks
public import ProverX64V3Clmul.Hash.Links
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Hash.Links

/-!
# The links' `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), and with their checks the
`Walks` the proof takes (`links_walks`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

set_option Elab.async false

sym_walk links.wEntry := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.entry.i links.entry.S
sym_walk links.w33 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c33.i links.c33.S
sym_walk links.w42 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c42.i links.c42.S
sym_walk links.w54 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c54.i links.c54.S
sym_walk links.w61 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c61.i links.c61.S
sym_walk links.w73 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c73.i links.c73.S
sym_walk links.w103 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c103.i links.c103.S
sym_walk links.w77 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c77.i links.c77.S
sym_walk links.w83 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c83.i links.c83.S
sym_walk links.w90 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c90.i links.c90.S
sym_walk links.w131 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c131.i links.c131.S
sym_walk links.w150 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c150.i links.c150.S
sym_walk links.w161 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c161.i links.c161.S
sym_walk links.w173 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c173.i links.c173.S
sym_walk links.w178 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c178.i links.c178.S
sym_walk links.w188 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c188.i links.c188.S
sym_walk links.w264 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c264.i links.c264.S
sym_walk links.w193 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c193.i links.c193.S
sym_walk links.w199 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c199.i links.c199.S
sym_walk links.w239 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c239.i links.c239.S
sym_walk links.w204 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c204.i links.c204.S
sym_walk links.w210 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c210.i links.c210.S
sym_walk links.w254 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c254.i links.c254.S
sym_walk links.w259 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c259.i links.c259.S
sym_walk links.w228 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c228.i links.c228.S
sym_walk links.w280 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c280.i links.c280.S
sym_walk links.w284 := run ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt links.cuts links.c284.i links.c284.S

end

public section

/-- **The copy's walks.** -/
theorem links_walks : Walks links ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code linksJt where
  wE := ⟨links.wEntry.S0, links.wEntry.S1, links.wEntry.S2, links.wEntry.S3, links.wEntry.S4,
    links.wEntry.trans (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
  w33 := ⟨_, _, links.w33, by decide +kernel, by decide +kernel⟩
  w42 := ⟨_, links.w42, by decide +kernel, by decide +kernel⟩
  w54 := ⟨_, links.w54, by decide +kernel, by decide +kernel⟩
  w61 := ⟨_, links.w61, by decide +kernel⟩
  w73 := ⟨_, _, links.w73, by decide +kernel, by decide +kernel⟩
  w103 := ⟨_, links.w103, by decide +kernel, by decide +kernel⟩
  w77 := ⟨_, _, links.w77, by decide +kernel, by decide +kernel⟩
  w83 := ⟨_, links.w83, by decide +kernel, by decide +kernel⟩
  w90 := ⟨_, _, _, links.w90, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w131 := ⟨_, _, _, links.w131, by decide +kernel, by decide +kernel⟩
  w150 := ⟨_, links.w150, by decide +kernel⟩
  w161 := ⟨_, _, links.w161, by decide +kernel, by decide +kernel⟩
  w173 := ⟨_, links.w173, by decide +kernel⟩
  w178 := ⟨_, links.w178, by decide +kernel⟩
  w188 := ⟨_, links.w188, by decide +kernel⟩
  w264 := ⟨_, _, links.w264, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w193 := ⟨_, links.w193, by decide +kernel⟩
  w199 := ⟨_, _, links.w199, by decide +kernel, by decide +kernel⟩
  w239 := ⟨_, links.w239, by decide +kernel, by decide +kernel⟩
  w204 := ⟨_, _, links.w204, by decide +kernel, by decide +kernel⟩
  w210 := ⟨_, _, links.w210, by decide +kernel, by decide +kernel⟩
  w254 := ⟨_, links.w254, by decide +kernel⟩
  w259 := ⟨_, links.w259, by decide +kernel⟩
  w228 := ⟨_, _, links.w228, by decide +kernel, by decide +kernel⟩
  w280 := ⟨_, links.w280, by decide +kernel⟩
  w284 := ⟨_, links.w284, by decide +kernel⟩

end

end ProverX64V3Clmul.Hash
