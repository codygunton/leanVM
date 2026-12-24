module

public import ProverAsm.Bus.X64.Products.RL.CD.Chunks

/-!
# `gkr::prove_products_with`: `RL`'s parts c and d, the run

From part c's entry `c0` to part e's entry `ve` (`c0_ve`): part c's cuts tree by tree (each tree's
old groups' block freed or kept, its new one allocated: `c0_h721` to `pm2_next`), part d's entry
`d0` (`d0_ve`), the chunks' loop when a tree has groups (`chA_cc0`), and the three trees'
`coarsen`s (`cc0_co0` to `co2_ve`). Part c's cuts come in order, so each is reached from the ones
before it only.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith
open ProverAsm.Bus.X64.Products.RL.E (XE)
open ProverAsm.Contract.Bus.Balance (CoarsenSpec)
open R BIN RL

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At part e's entry `ve` with part e's facts (`XE`), or at a stop. -/
abbrev XVe (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (s : MachineState) : Prop :=
  (∃ B ∈ [ve], CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B (XE T sc (Blk σ0 m0 T pool wp cell sc a)) s) ∨
    AtStop s

/-- From part c's cut `A` with its facts, at `ve` or a stop. -/
abbrev CVe (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2) : Prop :=
  ∀ g s, XAt k rt S σ0 T pool wp cell dtpoff sc a m0 A g s →
    Eventually (step1 Host.exe) (XVe k rt S σ0 T pool wp cell dtpoff sc a m0) s

/-- A step of part c to its cuts `Bs`, then `R` from each. -/
theorem xc_then {Bs : List Cut2} {R : MachineState → Prop} (hR : ∀ s, AtStop s → R s) {st : MachineState}
    (h : Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 Bs) st)
    (f : ∀ B ∈ Bs, ∀ g s, XAt k rt S σ0 T pool wp cell dtpoff sc a m0 B g s → Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R st :=
  h.bind fun s h' => h'.elim (fun ⟨B, hB, g, hB'⟩ => f B hB g s hB') fun hs => .done _ (hR s hs)

/-- A step of part d to its cuts `Bs`, then `R` from each. -/
theorem xd_then {Bs : List Cut2} {R : MachineState → Prop} (hR : ∀ s, AtStop s → R s) {st : MachineState}
    (h : Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 Bs) st)
    (f : ∀ B ∈ Bs, ∀ g s, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (PD rt σ0 m0 T pool wp cell dtpoff sc a B.i) g s → Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R st :=
  h.bind fun s h' => h'.elim (fun ⟨B, hB, g, hB'⟩ => f B hB g s hB') fun hs => .done _ (hR s hs)

/-- **Part d's run** (`d0 → ve`): tree 0's `coarsen` (`cc0`) directly when no tree has groups, else
through the chunks' loop (`chA_cc0`, the first tree with groups `kk - 1`); then the three
`coarsen`s and part e's entry. -/
theorem d0_ve (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hal : RustAllocSpec rt Sr) (hral : RustReallocSpec rt Sr)
    (hco : CoarsenSpec rt Sr) : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 d0 := by
  have hR : ∀ s, AtStop s → XVe k rt S σ0 T pool wp cell dtpoff sc a m0 s := fun _ h => .inr h
  have cc : ∀ g s, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) cc0
      (PD rt σ0 m0 T pool wp cell dtpoff sc a cc0.i) g s →
      Eventually (step1 Host.exe) (XVe k rt S σ0 T pool wp cell dtpoff sc a m0) s := fun _ _ h =>
    xd_then hR (cc0_co0 hp hpre hS hSr hco h) fun B hB _ _ h => by
      obtain rfl := List.mem_singleton.mp hB
      exact xd_then hR (co0_co1 hp hpre hS hSr hco h) fun B hB _ _ h => by
        obtain rfl := List.mem_singleton.mp hB
        exact xd_then hR (co1_co2 hp hpre hS hSr hco h) fun B hB _ _ h => by
          obtain rfl := List.mem_singleton.mp hB
          exact co2_ve hp hpre hS h
  intro _ _ h
  refine xd_then hR (d0_next hp hpre hS hSr hal h) fun B hB g s h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact cc g s h
  all_goals
    exact xd_then hR (chA_cc0 hp hpre hS hSr hral (by decide) h) fun B hB g s h => by
      obtain rfl := List.mem_singleton.mp hB
      exact cc g s h

/-- **Parts c and d's run** (`c0 → ve`): from part c's entry with its facts, tree by tree each old
groups' block freed (`cf<t> → fr<t>`) or kept and the new one allocated (`pm<t>`), part d's entry
`d0` (`d0_ve`); at part e's entry `ve` with part e's facts, or at a stop. -/
theorem c0_ve (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hpm : PosixMemalignSpec rt Sr)
    (hal : RustAllocSpec rt Sr) (hral : RustReallocSpec rt Sr) (hco : CoarsenSpec rt Sr) :
    CVe k rt S σ0 T pool wp cell dtpoff sc a m0 c0 := by
  have hR : ∀ s, AtStop s → XVe k rt S σ0 T pool wp cell dtpoff sc a m0 s := fun _ h => .inr h
  have D := d0_ve hp hpre hS hSr hal hral hco
  have P2 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 pm2 := fun _ _ h =>
    xc_then hR (pm2_next hp hpre hS h) fun B hB g s h => by
      obtain rfl := List.mem_singleton.mp hB
      exact D g s h
  have F2 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 fr2 := fun _ _ h =>
    xc_then hR (fr2_next hp hpre hS hSr hpm h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      exacts [P2 g s h, D g s h]
  have C2 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 cf2 := fun _ _ h =>
    xc_then hR (cf2_fr2 hp hpre hS hSr hfree h) fun B hB g s h => by
      obtain rfl := List.mem_singleton.mp hB
      exact F2 g s h
  have P1 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 pm1 := fun _ _ h =>
    xc_then hR (pm1_next hp hpre hS h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      exacts [C2 g s h, F2 g s h, D g s h]
  have F1 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 fr1 := fun _ _ h =>
    xc_then hR (fr1_next hp hpre hS hSr hpm h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl
      exacts [P1 g s h, C2 g s h, F2 g s h, D g s h]
  have C1 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 cf1 := fun _ _ h =>
    xc_then hR (cf1_fr1 hp hpre hS hSr hfree h) fun B hB g s h => by
      obtain rfl := List.mem_singleton.mp hB
      exact F1 g s h
  have P0 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 pm0 := fun _ _ h =>
    xc_then hR (pm0_next hp hpre hS h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      exacts [C1 g s h, F1 g s h, C2 g s h, F2 g s h, D g s h]
  have F0 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 fr0 := fun _ _ h =>
    xc_then hR (fr0_next hp hpre hS hSr hpm h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [P0 g s h, C1 g s h, F1 g s h, C2 g s h, F2 g s h, D g s h]
  have C0 : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 cf0 := fun _ _ h =>
    xc_then hR (cf0_fr0 hp hpre hS hSr hfree h) fun B hB g s h => by
      obtain rfl := List.mem_singleton.mp hB
      exact F0 g s h
  have H : CVe k rt S σ0 T pool wp cell dtpoff sc a m0 h721 := fun _ _ h =>
    xc_then hR (h721_next hp hpre hS h) fun B hB g s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [C0 g s h, F0 g s h, C1 g s h, F1 g s h, C2 g s h, F2 g s h, D g s h]
  intro _ _ h
  exact xc_then hR (c0_h721 hp hpre hS h) fun B hB g s h => by
    obtain rfl := List.mem_singleton.mp hB
    exact H g s h

end

end

end ProverAsm.Bus.X64.Products.RL.CD
