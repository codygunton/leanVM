module

public import ProverAsm.Bus.X64.Products.Build.Climb
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the next level comes into the `Vec` (992 to 603 or 641), and the loop

- `Full`: the block has all of the next level. `Rows.full`: so it is at once if the last row is full.
- `store_top`: the level is stored, and the loop goes on or ends.
- `LastRow`: the last row's product, as a step from 861 to 992. `to_low`: the loop from any of its heads to its end, given that step.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **The next level is computed** into the block at `q`, from the level `i`. -/
structure Full (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (i : Nat) (lv : Nat → Buf) (xs : Nat → List E) (q : BitVec 64) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 992)
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) ((q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u)) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  q8 : q.toNat % 8 = 0
  next : EsAt st.data.dmem q (nextOf (xs i))
  r12 : reg st.data .r12 = BitVec.ofNat 64 (((xs i).length + 3) / 4)
  r14 : reg st.data .r14 = P
  w96 : FW m0 st.data 96 (capOf (xs i).length)
  w160 : FW m0 st.data 160 q.toNat
  w224 : FW m0 st.data 224 (i + 2)

/-- **The last row's product** (861 to 992): of a row that is not full, with ones for the scalars that it lacks. -/
def LastRow (k : Nat) : Prop :=
  ∀ {B : Bufs} {u : Fin 3} {P : BitVec 64} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {i : Nat} {lv : Nat → Buf} {xs : Nat → List E} {q : BitVec 64} {σ' : RtState} {s0 st : MachineState} {R : MachineState → Prop},
    Rows rt S σ T pool wp tb cell sc g m0 k B u P h0 lines i lv xs q σ' st → i ≤ g.D → (xs i).length % 4 ≠ 0 → Reaches s0 st →
      (∀ st', Full rt S σ T pool wp tb cell sc g m0 k B u P h0 lines i lv xs q σ' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {B : Bufs} {R : MachineState → Prop} {u : Fin 3} {P q : BitVec 64} {i : Nat} {lv : Nat → Buf} {xs : Nat → List E}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Top'" => Top rt S σ T pool wp tb cell sc g m0 k
local notation "Full'" => Full rt S σ T pool wp tb cell sc g m0 k

theorem Rows.full (h : Rows rt S σ T pool wp tb cell sc g m0 k B u P h0 lines i lv xs q σ' st) (h4 : (xs i).length % 4 = 0) : Full' B u P h0 lines i lv xs q σ' st :=
  ⟨by rw [h.pc, ite_eq_left h4], h.hold, h.lev, h.q8, by rw [nextOf_split, ite_eq_left h4, List.append_nil]; exact h.rows, h.r12, h.r14, h.w96, h.w160, h.w224⟩

set_option maxHeartbeats 1000000 in
/-- **The next level is stored.** -/
theorem store_top (X : Cx') (F : Full' B u P h0 lines i lv xs q σ' st) (he : i % 2 = 0) (hi : i + 2 ≤ g.D) (hh : Has g u (fun j ↦ j % 2 = 0 ∧ j ≤ i) lv xs) (b120 : FW m0 h0 120 g.D) (hs : Reaches s0 st)
    (cont : ∀ st' lv' xs', Top' B u P h0 lines (i + 2) lv' xs' σ' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have Q := F.hold
  have hnd := own_nodup Q.kept
  have hst := (hh i (by omega)).1 ⟨he, le_rfl⟩
  have hx0 := hst.1
  obtain ⟨e0, e0'⟩ := (hh (i + 2) hi).2 (by omega)
  have hP : (g.P u).size = 2 ^ g.D := (sixteens_of X u).1
  obtain ⟨c1, c2, c3, c4, c5⟩ := cap_facts hx0
  have hpb : (P, 24 * (g.D + 1)) ∈ (q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have hqb : (q, 24 * capOf (xs i).length) ∈ (q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
  have lq := own_live Q.kept hqb
  have lp := own_live Q.kept hpb
  simp only at lq lp
  have hnd1 := (List.nodup_cons.mp hnd).2
  have hnot : (P, 24 * (g.D + 1)) ∉ restO B g u := fun h ↦ (List.nodup_cons.mp hnd1).1 (List.mem_append_right _ h)
  have hqp : (q, 24 * capOf (xs i).length) ≠ (P, 24 * (g.D + 1)) := fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ List.mem_append_left _ List.mem_cons_self)
  have r12 := F.r12
  have w96 := F.w96
  generalize hN : (xs i).length = N at *
  let vs : List (BitVec 64) := [off P (24 * (i + 2)), 0, BitVec.ofNat 64 (i + 2), BitVec.ofNat 64 g.D, P, BitVec.ofNat 64 (capOf N), q, BitVec.ofNat 64 ((N + 3) / 4)]
  have hrs : store.regions (ghosts m0 vs) = frameReg m0 :: [(off P (24 * (i + 2)), 24)] := rfl
  have vn : BinOp.add.apply .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (i + 2)) = BitVec.ofNat 64 (i + 4) := by rw [Lin.add_apply, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
  have hab : ∀ {b : Bool}, (above (.bin .add .W64 (.lit 2) (.var 20)) (.var 21)).eval (store.envAt k (ghosts m0 vs) st.data) = b → b = decide (g.D < i + 4) := fun h ↦ by
    have h : ((!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (i + 2))) (BitVec.ofNat 64 g.D)) && (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (i + 2))) (BitVec.ofNat 64 g.D))) = _ := h
    rw [vn, above_ofNat (by omega) (by omega)] at h
    exact h.symm
  have inP : ∀ x, InRange (off P (24 * (i + 2))) 24 x → InRange P (24 * (g.D + 1)) x := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := inr_off hx
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega)
  refine Q.walk H X.placed store_ok (fs := [(224, .var 20), (96, .var 23), (160, .var 24), (120, .var 21)]) (ms := [⟨1, 0, 8, .lit 0⟩]) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H Q.kept hpb).part (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) F.pc ⟨F.r14, r12, trivial⟩
    ⟨at_num F.w224, at_num w96, F.w160, at_num (Q.frame.word rfl (by decide) b120), trivial⟩
    (fun w hw ↦ by
      rw [List.mem_singleton.mp hw]
      refine at_word (i := 0) hrs rfl ?_ rfl
      have := (F.lev.hdr (i + 2) hi).cap
      rw [e0] at this
      rw [BitVec.add_zero]
      exact .ofNat (wordAt_of_usizeAt this)) trivial
    ⟨(rowPtr P (i + 2)).trans ((BitVec.add_zero _).symm.trans (congrArg (· + BitVec.ofInt 64 0) (base_at (i := 0) hrs rfl).symm)), trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨hpb, hnot⟩)
    (fun w hw p hp b n hb x hx ↦ by
      simp only [wStore, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (rw [List.mem_singleton.mp hp, hrs] at hb; cases hb; exact inP x hx)) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  all_goals
    have hd := hab G1.conds.1
    obtain ⟨Q1, sm⟩ := hlv1 rfl
    obtain ⟨-, f1, q1, r1, w1, z1⟩ := G1.live rfl
    have hv : Src st1.data.dmem ⟨q, capOf N⟩ (nextOf (xs i)) := by
      refine ⟨by rw [length_nextOf, hN]; exact c1, by show capOf N < 2 ^ 63; omega, lq.2.2.1, F.q8, Ag.es F.next fun j hj ↦ ?_⟩
      rw [length_nextOf, hN] at hj
      have hin : InRange q (24 * capOf N) (q + BitVec.ofNat 64 j) := inRange_lt' (by omega)
      exact sm _ (Q.kept.own_stk H hqb hin) fun _ hx ↦ hqp (own_eq Q.kept hqb hpb hin hx)
    have hdr : (Buf.mk q (capOf N)).At st1.data.dmem (off P (24 * (i + 2))) (nextOf (xs i)).length := by
      have h1 : Runtime.WordAt st1.data.dmem (off P (24 * (i + 2)) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (capOf N)).toNat := mem_of_allOf z1 (a := (1, 0, .var 23)) (.head _) _ 24 (by rw [hrs]; rfl)
      have h2 : Runtime.WordAt st1.data.dmem (off P (24 * (i + 2)) + BitVec.ofNat 64 8) 8 q.toNat := mem_of_allOf z1 (a := (1, 8, .var 24)) (.tail _ (.head _)) _ 24 (by rw [hrs]; rfl)
      have h3 : Runtime.WordAt st1.data.dmem (off P (24 * (i + 2)) + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 ((N + 3) / 4)).toNat := mem_of_allOf z1 (a := (1, 16, .var 25)) (.tail _ (.tail _ (.head _))) _ 24 (by rw [hrs]; rfl)
      rw [BitVec.add_zero, nat64 (by omega)] at h1
      rw [nat64 (by omega)] at h3
      exact hv.at h1 h2 (by rw [length_nextOf, hN]; exact h3)
    have hl1 : Lev g.D st1.data.dmem P (Function.update lv (i + 2) ⟨q, capOf N⟩) (Function.update xs (i + 2) (nextOf (xs i))) := by
      refine F.lev.change lp.2.2.2.2.2 (J := [i + 2]) (fun j hj ↦ by rw [List.mem_singleton.mp hj]; exact hi) (fun j hj ↦ have hne : j ≠ i + 2 := fun e ↦ hj (e ▸ List.mem_singleton_self _); ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩)
        (fun j hj ↦ by rw [List.mem_singleton.mp hj, Function.update_self, Function.update_self]; exact ⟨hdr, hv.val⟩) (fun x ⟨b, hb, hx⟩ hj ↦ ?_) (lv_apart Q.kept (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)) (List.nodup_append.mp hnd1).1)
      refine q1 x (Q.kept.own_stk H (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hx) fun p hp b' n hb' hx' ↦ hj (i + 2) (.head _) ?_
      rw [List.mem_singleton.mp hp, hrs] at hb'
      cases hb'
      have e : (off P (24 * (i + 2))).toNat = P.toNat + 24 * (i + 2) := toNat_add_ofNat _ _ (by omega)
      rw [List.mem_singleton.mp hp] at hx'
      simp only [e] at hx'
      omega
    have w224 : FW m0 st1.data 224 (i + 2 + 2) := by
      have h : Runtime.WordAt st1.data.dmem (gf m0 224) 8 (BinOp.add.apply .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (i + 2))).toNat := w1.1
      rw [vn, nat64 (by omega)] at h
      exact h
    refine cont st1 _ _ ⟨?_, by omega, hi, Q1.perm ?_, hl1, hh.set (layer_next hP hi hst) fun j _ ↦ by omega, r1.1, r1.2.1, r1.2.2.1, fun _ ↦ w224⟩ hs1
    rotate_left
    · have := (lvOwn_set (P := P) hi e0 ⟨q, capOf N⟩).append_right (restO B g u)
      rw [block_one (by show capOf N ≠ 0; omega)] at this
      exact this
  · rw [G1.stop _ rfl, ite_eq_right (by have := of_decide_eq_true hd.symm; omega)]
  · rw [G1.stop _ rfl, ite_eq_left (by have := of_decide_eq_false hd.symm; omega)]

/-- **The loop.** -/
theorem to_low (X : Cx') (D : Dx rt S Sd cell sc.off) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre rt Sr cur) (ProductsIntoPost Sr cur)) (hrow : LastRow rt S σ T pool wp tb cell sc g m0 k)
    (b464 : FW m0 h0 464 P.toNat) (b72 : FW m0 h0 72 (tb + addrOf inTaskDtpoffLabel).toNat) (b120 : FW m0 h0 120 g.D) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' lines' i lv xs, Top' B u P h0 lines' i lv xs σ'' st' → g.D < i + 2 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (n i : Nat), g.D < i + n → ∀ (st : MachineState) σ' lines lv xs, Top' B u P h0 lines i lv xs σ' st → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i hi st σ' lines lv xs t; have := t.le; omega
  | succ n ih =>
    intro i hi st σ' lines lv xs t hs
    by_cases h2 : i + 2 ≤ g.D
    · refine climb_rows X D hpi t h2 b464 b72 hs stop fun st1 σ1 lines1 q r1 hs1 ↦ ?_
      have go : ∀ st2, Full' B u P h0 lines1 i lv xs q σ1 st2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 := fun st2 F hs2 ↦
        store_top X F t.even h2 t.has b120 hs2 fun st3 lv3 xs3 t3 hs3 ↦ ih (i + 2) (by omega) st3 σ1 lines1 lv3 xs3 t3 hs3
      by_cases h4 : (xs i).length % 4 = 0
      · exact go st1 (r1.full h4) hs1
      · exact hrow r1 t.le h4 hs1 go
    · exact cont st σ' lines i lv xs t (by omega) hs

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.store_top
#guard_axioms ProverAsm.Bus.X64.Products.Build.to_low
