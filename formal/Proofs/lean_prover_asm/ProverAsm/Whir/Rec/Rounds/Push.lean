module

public import ProverAsm.Whir.Rec.Rounds.Fold
import ProverAsm.Transcript.X64Tier.Common
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A round of a level: the challenge joins the others (x86-64)

`round_push`: from directive 2420, with both tables folded, the code writes the challenge in the buffer of the level's challenges, which has room for four, and comes to the start of the next round (directive
2303) or, after the last, to directive 2431.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

theorem wW_run : ∀ j, j < 4 → run recCode jt cuts (atW j).i (atW j).S = some [⟨[], wW j, .at (if j < 3 then 2303 else 2431)⟩]
  | 0, _ => wW0
  | 1, _ => wW1
  | 2, _ => wW2
  | 3, _ => wW3
  | _ + 4, h => absurd h (by omega)

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {mid : List (BitVec 64 × Nat)} {rb : BitVec 64} {k j : Nat} {before : LevelState} {s0 st : MachineState}

/-- **The end of a round.** -/
theorem round_push (hp : Placed recCode k) (hS8 : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu) (hmu : 4 ≤ before.mu) (hj : j < 4) (h : FoldedAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st.data)
    (hpc : st.pc = Host.addrOf (k + 2420)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + if j < 3 then 2303 else 2431) → RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before (j + 1) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pp, pw, hB, hv, hw, hbp, h13, h14, hch, hmsg⟩ := h
  obtain ⟨-, -, -, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := j) (by omega)
  obtain ⟨-, g2, g3, g4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := j + 1) (by omega)
  set s := roundIter keccakF1600 before j with hs
  set s' := roundIter keccakF1600 before (j + 1) with hs'
  set n' := 2 ^ (before.mu - (j + 1)) with hn'
  have hsr : s'.rs = s.rs ++ [roundR before j] := rfl
  set own := [(pp, 24 * n'), (pw, 24 * n')] ++ (rb, 96) :: (mid ++ pb.blocks) with hown
  have hrb : (rb, 96) ∈ own := by simp [hown]
  have hl := hB.kept.la.2.2 _ (hB.kept.own.live _ hrb)
  have hEx : Extra S m0 st.data [(rb, 96)] := ⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨hl.1, hl.2.1, Nat.succ_pos 95⟩, fun r hr ↦ List.mem_singleton.mp hr ▸ fun q hq ↦ hB.kept.own_stk H hrb hq, List.pairwise_singleton _ _⟩
  obtain ⟨e0, e1, e2, we0, we1, we2, hcopy⟩ := e_words m0 hch
  rw [← fr_off] at we1 we2
  obtain ⟨cap, d1, d2, d3, d4, d5, c0, c8, c16⟩ := vec_words hB.rs.1.1
  have hcap : cap = 4 := by rw [← ProverAsm.Whir.Rec.Kit.usize_word d5, ProverAsm.Whir.Rec.Kit.usize_word hB.rs.2]
  subst hcap
  rw [f4] at c16
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [rb, pw, reg st.data .r13, e0, e1, e2]
  have hA : WideAt m0 recFrame [(rb, 96)] (atW j) g := rfl
  have b1 : ∀ {d : MachineData}, ((atW j).envAt k g d).base 1 = rb := fun {d} ↦ wide_base' (i := 0) (r := (rb, 96)) hA rfl
  have okW := List.all_eq_true.mp wW_ok j (by simp; omega)
  rw [Bool.and_eq_true] at okW
  obtain ⟨okw, okW⟩ := okW
  refine wide_walk H hB.kept hS8 hp (wW_run j hj) hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (aligned_of [752] rfl (by decide) H (by omega) hA) ⟨trivial, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine hB.kept.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact hbp
    · rfl
    · exact hB.r12
  · simp only [atW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wide_w hA c16
    · exact wide_w hA c0
    · refine wide_w hA ?_
      show WordAt _ _ 8 (((atW j).envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact c8
    · exact wide_w hA we0
    · exact wide_w hA we1
    · exact wide_w hA we2
    · refine wide_w hA ?_
      show WordAt _ _ 8 (BitVec.ofNat 64 (2 ^ 64 - 4)).toNat
      rw [toNat64 (by decide)]
      exact hB.neg
  obtain ⟨hk1, hf1, hx1⟩ := wide_leaf (f' := recFrame) (o := 8) H hAr hB.kept (by omega) hS8 hA hEx hl1 (rgv (al okW 0 rfl)) (by omega) okw (fun p hp' ↦ by
    simp only [limW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨0, (rb, 96), rfl, rfl, by show 24 * j + 24 ≤ 96; omega, fun q hq ↦ .inr ⟨_, hrb, hq⟩⟩)
  -- The bytes that the walk leaves: all off the stack but the new challenge's.
  have hkeep : ∀ q, ¬ scratchRet m0 S q → ¬ (rb.toNat + 24 * j ≤ q.toNat ∧ q.toNat < rb.toNat + (24 * j + 24)) → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ hx1 q h1 fun p hp' i r e hi ↦ by
    simp only [limW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · cases e
    · cases e
    · cases e
    · obtain rfl : i = 0 := by simpa using e.symm
      cases hi
      exact h2
  have hrw : NoWrap rb 96 := hl.2.1
  have hrbin : ∀ {q : BitVec 64}, rb.toNat + 24 * j ≤ q.toNat ∧ q.toNat < rb.toNat + (24 * j + 24) → InRange rb 96 q := fun {q} hq ↦ (inRange_iff hrw).mpr (by omega)
  have hos : ∀ b ∈ own, b ≠ (rb, 96) → ∀ q, InRange b.1 b.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun b hb hne q hq ↦
    hkeep q (hB.kept.own_stk H hb hq) fun h ↦ hne (live_eq hB.kept.la (hB.kept.own.live _ hb) (hB.kept.own.live _ hrb) hq (hrbin h))
  have hps1 : OwnSame [(a.ps, proverStateBytes)] st.data.dmem st1.data.dmem := fun b hb q hq ↦ by
    obtain rfl := List.mem_singleton.mp hb
    exact hkeep q (fun h ↦ H.stk_blocks h ⟨_, List.mem_cons_self, hq⟩) fun h ↦ hB.kept.own_ps H hrb (hrbin h) hq
  have hnd := own_nodup hB.kept.own hB.kept.la
  have t := take_out (X := [(pp, 24 * n'), (pw, 24 * n')]) (b := (rb, 96)) (Y := mid ++ pb.blocks) hnd
  have hs1 : OwnSame ([(pp, 24 * n'), (pw, 24 * n')] ++ (mid ++ pb.blocks)) st.data.dmem st1.data.dmem := fun b hb ↦ hos b (t.1 b hb).1 (t.1 b hb).2
  have hwd := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord (atW j) (wW j) 0 (o + 8) v = true) ↦ wide_fr hA hl1 h
  have hwr := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord (atW j) (wW j) 1 o v = true) ↦ wide_word (i := 0) (r := (rb, 96)) hA hl1 h rfl
  have hoff : ∀ o, off (off rb (24 * j)) o = rb + BitVec.ofNat 64 (24 * j + o) := fun o ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnew : BytesAt st1.data.dmem (off rb (24 * j)) (roundR before j).toBytes := hcopy _ _ (hwr (al okW 9 rfl)) (by rw [hoff]; exact hwr (al okW 10 rfl)) (by rw [hoff]; exact hwr (al okW 11 rfl))
  have hfl : (s.rs.flatMap E.toBytes).length = 24 * j := by rw [length_flatMap (n := 24) (fun x ↦ NativeProver.Transcript.length_toBytes x), f4]
  have hold : BytesAt st1.data.dmem rb (s.rs.flatMap E.toBytes) := fun i hi ↦ by
    rw [← hB.rs.1.2.2 i hi]
    rw [hfl] at hi
    have e : (rb + BitVec.ofNat 64 i).toNat = rb.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hrw; omega)
    have hin : InRange rb 96 (rb + BitVec.ofNat 64 i) := inRange_lt' (by omega)
    exact hkeep _ (hB.kept.own_stk H hrb hin) (by rw [e]; omega)
  have hrsE : EsAt st1.data.dmem rb s'.rs := by
    refine ⟨by rw [g4]; unfold NoWrap at hrw ⊢; omega, ?_⟩
    rw [hsr, List.flatMap_append]
    have : BytesAt st1.data.dmem (rb + BitVec.ofNat 64 (s.rs.flatMap E.toBytes).length) ([roundR before j].flatMap E.toBytes) := by rw [hfl]; simpa using hnew
    exact ProverAsm.Transcript.X64Tier.BytesAt.append hold this
  have e136 := hf1.fr (o := 136) (n := 16) rfl (by decide)
  have h152 : WordAt st1.data.dmem (fr m0 (136 + 16)) 8 (BitVec.ofNat 64 s'.rs.length).toNat := by rw [g4]; exact hwd (o := 152) (al okW 8 rfl)
  have w136 : WordAt st1.data.dmem (fr m0 136) 8 (BitVec.ofNat 64 4).toNat := hf1.frWord c0 rfl (by decide)
  have w144 : WordAt st1.data.dmem (fr m0 (136 + 8)) 8 rb.toNat := hf1.frWord (o := 144) c8 rfl (by decide)
  have hpm : ∀ b ∈ pb.blocks, b ∈ [(pp, 24 * n'), (pw, 24 * n')] ++ (mid ++ pb.blocks) := fun b hb ↦ by simp [hb]
  have hcl : within (frOf (limW j)) wroteR = true := rfl
  refine cont st1 hl1.2.2 ⟨σ1, lines, pb, sp, pp, pw, 24 * n', 24 * n', ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_, fun h ↦ (hf1.fr (o := 1168) (n := 48) rfl (by decide)).es (hmsg h), (leaf_reg hl1 (rgv (al okW 2 rfl))).trans (wide_ptr hA 3136),
    (leaf_reg hl1 (rgv (al okW 3 rfl))).trans (wide_ptr hA 3184), by rw [leaf_reg hl1 (rgv (al okW 4 rfl))]; exact h14⟩ hr1
  · exact
      { kept := hk1
        frame := (hB.frame.trans (hf1.mono hcl)).mono (by decide)
        os := hB.os.trans (hs1.sub fun b hb ↦ by simp [hb])
        holds := hB.holds
        state := Eqs.proverState (own := pb.blocks) (Eqs.ofOwn hps1 (.inr ⟨_, List.mem_singleton_self _, rfl, Nat.le_refl _⟩)) (hs1.sub hpm) (fun _ h ↦ h) hB.state
        rs := ⟨⟨vec_of w136 w144 h152 (by decide) (by rw [g4]; omega) d3 d4, hrsE⟩, (e136.mono (by decide)).usize hB.rs.2⟩
        neg := hf1.frWord hB.neg rfl (by decide)
        r12 := leaf_reg hl1 (rgv (al okW 1 rfl))
        r15 := (leaf_reg hl1 (rgv (al okW 5 rfl))).trans hB.r15 }
  · exact
      { poly := ⟨(hf1.fr (o := 496) (n := 24) rfl (by decide)).vec hv.1, (Eqs.ofOwn hs1 (.inr ⟨(pp, 24 * n'), by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hv.2⟩
        weight := (Eqs.ofOwn hs1 (.inr ⟨(pw, 24 * n'), by simp, rfl, by rw [Array.length_toList, g3]⟩)).es hw
        wp := hwd (o := 464) (al okW 6 rfl)
        wc := ⟨_, h13, hwd (o := 184) (al okW 7 rfl)⟩
        sizes := ⟨g2, g3⟩ }

end

#guard_axioms round_push

end ProverAsm.Whir.Rec.Rounds
