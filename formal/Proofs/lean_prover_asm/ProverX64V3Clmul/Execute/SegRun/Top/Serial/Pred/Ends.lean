module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.NoneDrops

/-!
# `segments::run`'s serial part (x86-64): `predict`'s loop's three ways on

From a template of the loop, by a leaf that writes the frame only: the next offset (`AtP.again`), every offset done
(`AtE`, 989, `AtP.ends`), or `None` (1007, `AtP.nones`, from there back to the loop's head).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Trace (add_apply)

@[expose] public section

/-- **`predict`'s loop's result** `a`, in the ghosts `g` and memory `d`. -/
structure EndD [Host] (c : Ctx) (X : PredX) (a : List Arg) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  ghosts : PredG c X g
  data : PredD c X g d
  args : predTo X (X.at1 c) (X.at2 c) X.f1.length = some a
  aLen : g 152 = BitVec.ofNat 64 a.length
  aCap : a.length ≤ (g 150).toNat
  aEl : ArgsEl d (g 151) a

/-- **`predict`'s loop done**, at the template `A`. -/
structure AtE [Host] (c : Ctx) (X : PredX) (A : Cut2) (a : List Arg) (σ : RtState) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  held : PLoop c X A σ g st
  fin : EndD c X a g st.data.dmem

/-- The next offset's ghosts. -/
def nextSg (s : List (Nat × Sym)) : Bool :=
  decide (sv s 156 = .bin .add .W64 (.var 156) (.lit 1) ∧ sv s 157 = .bin .add .W64 (.lit 32) (.var 157) ∧
    sv s 158 = .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 157)) (.lit 18446744073709551588))

end

public section

theorem next_curs (x : BitVec 64) (o : Nat) :
    BitVec.ofNat 64 32 + (x + BitVec.ofNat 64 (32 * o + 28)) = x + BitVec.ofNat 64 (32 * (o + 1) + 28) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

variable [Host] {c : Ctx} {X : PredX} {A : Cut2} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState}

section
variable (hpre : EntryPre c) (hL : Layout c) (h : AtP c X A o a σ g st) {ra : List (Nat × Nat)}
  (hra : A.rs = baseRs ++ ra) (hm : Match (A.envAt c.k g st.data) S st'.data)
include hpre hL h hra hm

/-- **To the next offset**, the arguments the same. -/
theorem AtP.again (hd : edOk A pl S = true) (hn : nextSg (sg A pl S) = true)
    (hpc : st'.pc = Host.addrOf (c.k + 704)) (ho : o + 1 < X.f1.length)
    (hargs : predTo X (X.at1 c) (X.at2 c) (o + 1) = some a) : ∃ g', AtP c X pl (o + 1) a σ g' st' := by
  obtain ⟨e1, e2, e3⟩ := of_decide_eq_true hn
  have ev : ∀ {j : Nat} {x : Sym}, sv (sg A pl S) j = x →
      gOf (sg A pl S) (A.envAt c.k g st.data) j = x.eval (A.envAt c.k g st.data) := fun hj ↦ by
    show (sv _ _).eval _ = _
    rw [hj]
  have h157 : gOf (sg A pl S) (A.envAt c.k g st.data) 157 = BitVec.ofNat 64 32 + g 157 := (ev e2).trans (add_apply _ _)
  refine ⟨_, (h.to1 hpre hL hra hm hd hpc ho ?_ ?_ hargs rfl rfl (by decide) rfl ?_).1⟩
  · rw [ev e1]
    show BinOp.apply .add .W64 (g 156) (BitVec.ofNat 64 1) = _
    rw [h.loop.g156, add_apply, ← BitVec.ofNat_add]
  · rw [h157, h.loop.g157, next_curs]
  · rw [ev e3, h157]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 157)) (BitVec.ofNat 64 18446744073709551588) = _
    rw [add_apply, add_apply]

/-- **`None`** at the offset `o`: back to the loop's head from iteration 2. -/
theorem AtP.nones (hM : PredM c X) (hp : PlacedBut 2006 code c.k) (hfree : FreeSpec c.rt (c.S + walkFrame)) (hd : edOk A pn S = true)
    (hpc : st'.pc = Host.addrOf (c.k + 1007))
    (hno : predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = none) :
    Eventually (step1 Host.exe) (Quit c X.y X.u X.es' X.bl X.tb) st' := by
  have hg : ∀ j ∈ loopGh, gOf (sg A pn S) (A.envAt c.k g st.data) j = g j := edOk_3 hd
  obtain ⟨h1, -⟩ := h.held.next hpre hL (B := pn) hra hm (rest := []) rfl (bd := []) rfl
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc sg_low limA_fr limA_64 (edOk_1 hd)
    (edOk_2 hd) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil)
  rw [← predOwn_congr hg] at h1
  have hG := h.loop.ghosts.congr fun j hj ↦ hg j (List.mem_append_left _ hj)
  have hq := hM.none (predTo_stop hno) h.loop.oLt
  obtain ⟨hc, hE⟩ := hM.back hq
  refine (none_1007 hp hpre hL hfree (fb := [(gOf (sg A pn S) (A.envAt c.k g st.data) 90, 32 * X.f1.length)])
    (.inl ⟨hG.flag, _, rfl, rfl⟩) hc hE (h1.perm ?_)).mono fun _ h ↦ ⟨hq, h⟩
  unfold predOwn hdA hdC hdD
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).trans (((List.perm_append_comm_assoc _ _ _).append_left _).trans
    (List.perm_append_comm_assoc _ _ _))

/-- **To the loop's end.** -/
theorem AtP.ends (hd : edOk A pe S = true) (hpc : st'.pc = Host.addrOf (c.k + 989)) (ho : o + 1 = X.f1.length)
    (hargs : predTo X (X.at1 c) (X.at2 c) (o + 1) = some a) : ∃ g', AtE c X pe a σ g' st' := by
  have hg : ∀ j ∈ loopGh, gOf (sg A pe S) (A.envAt c.k g st.data) j = g j := edOk_3 hd
  obtain ⟨h1, h2⟩ := h.held.next hpre hL (B := pe) hra hm (rest := []) rfl (bd := []) rfl
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc sg_low limA_fr limA_64 (edOk_1 hd)
    (edOk_2 hd) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil)
  rw [← predOwn_congr hg] at h1
  have hc := h.held.core
  exact ⟨_, h1,
    { ghosts := h.loop.ghosts.congr fun j hj ↦ hg j (List.mem_append_left _ hj)
      data := h.loop.data.move h.loop.ghosts hc h2 (fun b hb ↦ ⟨by
          unfold predOwn
          simp only [List.mem_append] at hb ⊢
          tauto, fun _ hy ↦ absurd hy List.not_mem_nil⟩) fun j hj ↦ hg j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> decide)
      args := ho ▸ hargs
      aLen := (hg 152 (by decide)).trans h.loop.aLen
      aCap := by rw [hg 150 (by decide)]; exact h.loop.aCap
      aEl := by
        rw [hg 151 (by decide)]
        exact h.loop.aEl.move h.loop.aCap hc h2 fun b hb ↦ ⟨by
          unfold predOwn
          simp only [List.mem_append] at hb ⊢
          tauto, fun _ hy ↦ absurd hy List.not_mem_nil⟩ }⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
