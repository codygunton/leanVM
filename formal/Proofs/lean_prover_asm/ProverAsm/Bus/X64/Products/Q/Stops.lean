module

public import ProverAsm.Bus.X64.Products.Stops
public import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s panics

Each of `Q`'s panics (`qPanics`) calls a stop entry: from a state there whose 8 bytes below RSP are
data memory, its walk from `stopS` reaches the stop (`q_panic_site`); so does a walk's leaf there,
RSP the local area's base (`q_panic_leaf`).
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wStop9125 := run code jumpTargets [] 9125 stopS
sym_walk wStop9128 := run code jumpTargets [] 9128 stopS
sym_walk wStop9131 := run code jumpTargets [] 9131 stopS
sym_walk wStop8686 := run code jumpTargets [] 8686 stopS
sym_walk wStop8724 := run code jumpTargets [] 8724 stopS
sym_walk wStop9114 := run code jumpTargets [] 9114 stopS
sym_walk wStop9179 := run code jumpTargets [] 9179 stopS
sym_walk wStop8918 := run code jumpTargets [] 8918 stopS
sym_walk wStop9185 := run code jumpTargets [] 9185 stopS
sym_walk wStop8751 := run code jumpTargets [] 8751 stopS
sym_walk wStop8753 := run code jumpTargets [] 8753 stopS
sym_walk wStop8758 := run code jumpTargets [] 8758 stopS
sym_walk wStop8760 := run code jumpTargets [] 8760 stopS
sym_walk wStop8953 := run code jumpTargets [] 8953 stopS
sym_walk wStop8959 := run code jumpTargets [] 8959 stopS
sym_walk wStop8966 := run code jumpTargets [] 8966 stopS
sym_walk wStop8973 := run code jumpTargets [] 8973 stopS
sym_walk wStop8975 := run code jumpTargets [] 8975 stopS
sym_walk wStop8981 := run code jumpTargets [] 8981 stopS
sym_walk wStop8994 := run code jumpTargets [] 8994 stopS
sym_walk wStop9005 := run code jumpTargets [] 9005 stopS
sym_walk wStop9013 := run code jumpTargets [] 9013 stopS
sym_walk wStop9020 := run code jumpTargets [] 9020 stopS
sym_walk wStop9030 := run code jumpTargets [] 9030 stopS
sym_walk wStop9108 := run code jumpTargets [] 9108 stopS
sym_walk wStop9171 := run code jumpTargets [] 9171 stopS
sym_walk wStop9195 := run code jumpTargets [] 9195 stopS
sym_walk wStop9199 := run code jumpTargets [] 9199 stopS

end

set_option hygiene false in
/-- A site's case of `q_panic_site`: its walk ends at a call of a stop entry. -/
local macro "site" w:ident : tactic =>
  `(tactic| exact stop_call hp $w (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap)

public section

variable [Host] {k : Nat}

/-- **A panic of `Q`**: from a state at one of `qPanics` whose 8 bytes below RSP are data memory, the
run is at a stop. -/
theorem q_panic_site (hp : Placed code k) {d : Nat} (hd : d ∈ qPanics) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [qPanics, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · site wStop9125
  · site wStop9128
  · site wStop9131
  · site wStop8686
  · site wStop8724
  · site wStop9114
  · site wStop9179
  · site wStop8918
  · site wStop9185
  · site wStop8751
  · site wStop8753
  · site wStop8758
  · site wStop8760
  · site wStop8953
  · site wStop8959
  · site wStop8966
  · site wStop8973
  · site wStop8975
  · site wStop8981
  · site wStop8994
  · site wStop9005
  · site wStop9013
  · site wStop9020
  · site wStop9030
  · site wStop9108
  · site wStop9171
  · site wStop9195
  · site wStop9199

/-- **A leaf at a panic of `Q`**, RSP the local area's base: the run reaches the stop. -/
theorem q_panic_leaf (hp : Placed code k) {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ P g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0)) {d : Nat}
    (hd : d ∈ qPanics) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  stop_leaf hpre hS hAs hA hm hrsp (q_panic_site hp hd hpc)

end

end ProverAsm.Bus.X64.Products.Q
