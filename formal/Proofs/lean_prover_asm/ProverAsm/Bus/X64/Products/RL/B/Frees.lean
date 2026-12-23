module

public import ProverAsm.Bus.X64.Products.RL.B.Alloc
public import ProverAsm.Bus.X64.Products.RL.B.Walks

/-!
# `RL`'s scalar message (part b): the frees after a tree's message

From the slots' `free` (`sf`, 7025) the old values' `free` (7035), the old runs' (7050), the second
runs' (7062), then the next tree's turn or part f (`next`): four walks between `Plain` cuts
(`b_plainWalk`, `plainOk`), part b's facts carried (`XB`). At `next t` they are `TreesLive`, the
`SplitEq`'s tables live, the trees' blocks apart and none a scratch's line (`xb_LS`, `bsS_next`):
the new values and runs are in tree `t`'s state.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

theorem tgts_7035 : ∀ t < 3, (tgts t).find? (·.i == 7035) = some (cutAt t 7035)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

theorem tgts_7050 : ∀ t < 3, (tgts t).find? (·.i == 7050) = some (cutAt t 7050)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

theorem tgts_7062 : ∀ t < 3, (tgts t).find? (·.i == 7062) = some (cutAt t 7062)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

theorem tgts_next : ∀ t < 3, (tgts t).find? (·.i == (next t).i) = some (next t)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

/-- At `next t` part b holds the trees' and the `SplitEq`'s `Vec`s (`LS`), as at a turn's head. -/
theorem bsS_next : ∀ t < 3, bsS t (next t).i = LS
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **One walk of tree `t` between `Plain` cuts** from cut `i` to the cut `o` (`plainOk`, the target
`B`): a free's or an allocation's. -/
theorem b_plainStep (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr)
    {t i o : Nat} {B : Cut2}
    (hw : walkOk t (cutAt t i) (tgts t) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true)
    (hpl : plainOk t (cutAt t i) (tgts t) [o] (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true)
    (hB : (tgts t).find? (·.i == o) = some B) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t i) st) :
    Eventually (step1 Host.exe) (fun s => BAt (tB t o) k rt S σ0 T pool wp cell dtpoff sc a m0 B s ∨ AtStop s) st := by
  have hi : B.i = o := by have h := List.find?_some hB; simpa using h
  obtain ⟨g, hA⟩ := hA
  cases hr : run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S with
  | none => rw [hr] at hpl; cases hpl
  | some lv =>
    rw [hr] at hw hpl
    refine (b_plainWalk hp hpre hS hSr hfree hal hmal hral hA hr hw hpl).mono fun s h => h.imp_left ?_
    rintro ⟨n, hn, B', hB', h⟩
    rw [List.mem_singleton.mp hn, hB] at hB'
    cases hB'
    rw [hi] at h
    exact h

/-- `PR` with weaker facts of the part's. -/
theorem _root_.ProverAsm.Bus.X64.Products.RL.PR.imp {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {d : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hX : ∀ σ, X σ g d → X' σ g d) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d :=
  let ⟨σ, hrt, hl, hp, hx⟩ := h.rt
  h.at h.base (fun _ _ => rfl) hrt hl hp (hX σ hx)

/-- **The frees after tree `t`'s message**: from after the slots' `free` (7025) to `next t`, the
old values and runs freed, part b's facts carried. -/
theorem b_frees (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr)
    {t : Nat} (ht : t < 3)
    {st : MachineState} (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 7025) st) :
    Eventually (step1 Host.exe)
      (fun s => BAt (tB t (next t).i) k rt S σ0 T pool wp cell dtpoff sc a m0 (next t) s ∨ AtStop s) st := by
  have step := fun {i o : Nat} {B : Cut2} hw hpl hB {st : MachineState} hA =>
    b_plainStep (t := t) (i := i) (o := o) (B := B) hp hpre hS hSr hfree hal hmal hral hw hpl hB (st := st) hA
  refine (step (e7025 t ht) (p7025 t ht) (tgts_7035 t ht) hA).bind fun s h => ?_
  rcases h with h | h
  swap
  · exact .done _ (.inr h)
  rw [tB_ne (by decide : (7035 : Nat) ≠ 6371)] at h
  refine (step (e7035 t ht) (p7035 t ht) (tgts_7050 t ht) h).bind fun s h => ?_
  rcases h with h | h
  swap
  · exact .done _ (.inr h)
  rw [tB_ne (by decide : (7050 : Nat) ≠ 6371)] at h
  refine (step (e7050 t ht) (p7050 t ht) (tgts_7062 t ht) h).bind fun s h => ?_
  rcases h with h | h
  swap
  · exact .done _ (.inr h)
  rw [tB_ne (by decide : (7062 : Nat) ≠ 6371)] at h
  exact step (e7062 t ht) (p7062 t ht) (tgts_next t ht) h

/-- **Part b's facts at its exit** (part f's `.LBB384_1001`, 8474): the trees' and the `SplitEq`'s
`Vec`s held (`xb_LS`), each tree's values and runs within their capacities (`ValsFit`, `RunsFit`). -/
def XF (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ((TreesLive bk σ g ∧ SplitEqLive bk σ g) ∧ TreesApart g ∧ NoLine T sc (liveBlocks g) d.dmem ∧
    LinesLive T sc σ d.dmem) ∧ ValsFit g ∧ RunsFit g

/-- **After tree `t`'s message**: from after the slots' `free` (7025) at the next tree's turn with
its facts (`t < 2`), at part f's `.LBB384_1001` (8474) with `XF` after the third (`t = 2`), or at a
stop. -/
theorem b_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t : Nat} (ht : t < 3)
    {st : MachineState} (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 7025) st) :
    Eventually (step1 Host.exe) (fun s => (t < 2 ∧ BAt (t + 1) k rt S σ0 T pool wp cell dtpoff sc a m0
        (cutAt (t + 1) 6371) s) ∨
      (t = 2 ∧ ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutF 8474)
        (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
          (XF T sc (Blk σ0 m0 T pool wp cell sc a)) g d) g s) ∨ AtStop s) st := by
  refine (b_frees hp hpre hS hSr hfree hal hmal hral ht hA).mono fun s h => ?_
  rcases h with ⟨g, h⟩ | h
  · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact .inl ⟨by decide, g, h⟩
    · exact .inl ⟨by decide, g, h⟩
    · refine .inr (.inl ⟨rfl, g, h.mapP fun ⟨hb, hpr⟩ => ⟨hb, hpr.imp fun σ hx => ?_⟩⟩)
      have hx' := (xb_LS (t := 2) (i := 8474) rfl).mp hx
      rw [fS_LS 2 (by decide) 8474 (by decide)] at hx'
      exact ⟨hx'.1, fitOk_base.mp hx'.2.2⟩
  · exact .inr (.inr h)

/-- **Part b's facts at a tree's turn from `XF`** (what part b leaves at its exit, and takes at its
first tree's turn): the values' ranges from their fit and the live blocks (`xb_turn`). -/
theorem _root_.ProverAsm.Bus.X64.Products.RL.PR.xbTurn {t : Nat} (ht : t < 3) {bk : BitVec 64 × Nat → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a (XF T sc bk) g d) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a (XB t T sc bk 6371) g d :=
  let ⟨_, hrt, hl, hp, hx⟩ := h.rt
  h.at h.base (fun _ _ => rfl) hrt hl hp (xb_turn hrt.2.1.1.2.2 hx.1 hx.2.1 hx.2.2 ht)

end

end

end ProverAsm.Bus.X64.Products.RL.B
