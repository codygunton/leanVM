module

public import ProverAsm.Bus.X64.LeafFns.Push.Arms
import ProverAsm.Contract.Prove.ImageTransform
import ProverX64V3Clmul.Shim.Start.Callees.RHintVecDrop
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: what its recursive call takes

- `pieces_len`, `pushTerms_size`, `acc_size`: the number of terms;
- `child_pre`: the precondition of the call on a `Sum`'s child, from the state at the call.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil inRegions_one vblk scratchRet_of_scratch)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord Piece addTerm pushTerms pushPiece)
open ProverAsm.Bus.X64.Balance.Steps (addTerm_size_le)

set_option linter.unusedSectionVars false

public section

/-! ## The number of terms -/

mutual
theorem pieces_len (p q : Nat) : ∀ c : Coord, (c.pieces p).length = (c.pieces q).length
  | .const _ | .col _ | .scaled _ _ | .prod _ _ _ | .index | .publicCol _ => rfl
  | .sum cs => piecesList_len p q cs
theorem piecesList_len (p q : Nat) : ∀ cs : List Coord, (Coord.piecesList p cs).length = (Coord.piecesList q cs).length
  | [] => rfl
  | c :: cs => by
    show (Coord.pieces p c ++ Coord.piecesList p cs).length = (Coord.pieces q c ++ Coord.piecesList q cs).length
    rw [List.length_append, List.length_append, pieces_len p q c, piecesList_len p q cs]
end

theorem pushPiece_size (w : E) (st : Array Term × E) (p : Piece) : (pushPiece w st p).1.size ≤ st.1.size + 1 := by
  rcases p with v | ⟨s, _ | c⟩
  · exact Nat.le_succ _
  · exact addTerm_size_le _ _
  · exact addTerm_size_le _ _

theorem pushTerms_size (pub : Nat) (w : E) (c : Coord) (st : Array Term × E) : (pushTerms pub w c st).1.size ≤ st.1.size + (c.pieces 0).length := by
  rw [pieces_len 0 pub c]
  unfold pushTerms
  generalize c.pieces pub = l
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    have h1 := ih (pushPiece w st p)
    have h2 := pushPiece_size w st p
    rw [List.foldl_cons, List.length_cons]
    omega

/-- The result after the first `j` children. -/
@[expose] def acc (pub : Nat) (w : E) (cs : List Coord) (st : Array Term × E) (j : Nat) : Array Term × E :=
  (cs.take j).foldl (fun st c ↦ pushTerms pub w c st) st

/-- **The terms before child `j` and the child's are few enough.** -/
theorem acc_size {pub : Nat} {w : E} : ∀ {cs : List Coord} {st : Array Term × E} {j : Nat} (hj : j < cs.length),
    (acc pub w cs st j).1.size + (cs[j].pieces 0).length ≤ st.1.size + (Coord.piecesList 0 cs).length
  | c :: cs, st, 0, _ => by
    show st.1.size + (c.pieces 0).length ≤ st.1.size + (c.pieces 0 ++ Coord.piecesList 0 cs).length
    rw [List.length_append]
    omega
  | c :: cs, st, j + 1, hj => by
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    have h1 := acc_size (pub := pub) (w := w) (cs := cs) (st := pushTerms pub w c st) (j := j) hj'
    have h2 := pushTerms_size pub w c st
    show (acc pub w cs (pushTerms pub w c st) j).1.size + (cs[j].pieces 0).length ≤ st.1.size + (c.pieces 0 ++ Coord.piecesList 0 cs).length
    rw [List.length_append]
    omega

/-! ## The precondition -/

section
variable [Host] {rt : Runtime} {S Sc Sf k : Nat} {σ σ1 : RtState} {m d : MachineData} {gv r0 : List Blk}
  {r : Array Term × E} {cs : List Coord} {w : E} {pub : Nat} {ts : Array Term} {kc : E} {tp p : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64}

/-- **A range that the call was given**: apart from what the runtime may hand out, off the stack and the GOT slots. -/
structure Given (z : Pm) (b : Blk) : Prop where
  pos : 0 < b.2
  nw : NoWrap b.1 b.2
  got : GotApart b.1 b.2
  byte : ∀ a, InRange b.1 b.2 a → ¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a

theorem given (h : PushTermsPre rt S σ (.sum cs) w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) :
    ∀ b ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)] ++ pushTermsRodata, Given (pm rt Sf σ m gv r0) b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨h1, -⟩, h3, -⟩, -⟩ := h
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨g1, -, g3⟩ := h1 b (List.mem_append_left _ hb)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨Nat.succ_pos _, g1.1, g3, fun a ha ↦ (F.ok.wl a ⟨(reg m .rcx, 24), .head _, ha⟩).2.imp_right (·.1)⟩
    · exact ⟨Nat.succ_pos _, g1.1, g3, fun a ha ↦ ⟨(F.w a ha).2.1, (F.w a ha).2.2.2⟩⟩
    · exact ⟨Nat.succ_pos _, g1.1, g3, fun a ha ↦ (F.ok.wl a ⟨(reg m .r8, 24), .tail _ (.head _), ha⟩).2.imp_right (·.1)⟩
  · obtain ⟨g1, -, g3⟩ := h3 b hb
    refine ⟨?_, g1.1, g3, fun a ha ↦ ⟨(F.ro b hb a ha).2.1, (F.ro b hb a ha).2.2.2⟩⟩
    simp only [pushTermsRodata, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Nat.succ_pos _

/-- A range off a callee's stack. -/
theorem off_stack {z : Pm} (C : z.Ok) (hsp : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) {b : Blk} (h0 : 0 < b.2) (hnw : NoWrap b.1 b.2)
    (hb : ∀ a, InRange b.1 b.2 a → ¬ scratchRet z.m0 z.S a) : OffStack d Sc b.1 b.2 := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have e : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf d).toNat - Sc := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hsp, s4]; omega)
  refine ⟨hnw, apart_of_disjoint hnw ?_ h0 (by omega) fun a ha hs ↦ hb a ha (C.callee_stack hsp hSc hs)⟩
  show (rspOf d - BitVec.ofNat 64 Sc).toNat + (Sc + 8) ≤ 2 ^ 64
  rw [e, hsp, s4]
  omega

/-- **The precondition of the call on child `j`.** -/
theorem child_pre (h : PushTermsPre rt S σ (.sum cs) w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) {j : Nat} (hj : j < cs.length)
    {P : DataMem → Prop} (H : HeldO (pm rt Sf σ m gv r0) (blG g) [] P σ1 d) (hsp : rspOf d = (pm rt Sf σ m gv r0).base) (hSc : S + 112 * cs[j].height + 112 ≤ Sf)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat) (hnw : NoWrap p (32 * cs.length))
    (rdi : reg d .rdi = off p (32 * j)) (rsi : reg d .rsi = reg m .rsi) (rdx : reg d .rdx = reg m .rdx) (rcx : reg d .rcx = reg m .rcx) (r8 : reg d .r8 = reg m .r8)
    (ht : TermsAt d.dmem (reg m .rcx) (g 40) r.1) (hc : UsizeAt d.dmem (reg m .rcx) (g 30).toNat) (hk : BytesAt d.dmem (reg m .r8) r.2.toBytes) :
    PushTermsPre rt S σ1 cs[j] w pub r.1 r.2 (g 40) (g 30).toNat (fun a ↦ inputs a ∧ (m.dmem.get? a).isSome) d := by
  have G := given h F
  have C := F.ok
  obtain ⟨-, -, -, -, hin, hw, hpub, hpl, -, -, -, -, htab, hjt, ⟨⟨-, h2⟩, h3, h4⟩, -⟩ := h
  have hnw' : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
  have ep : (off p (32 * j)).toNat = p.toNat + 32 * j := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have crd : ∀ d' : DataMem, (∀ a, inputs a ∧ (m.dmem.get? a).isSome → d'.get? a = d.dmem.get? a) → TCoordAt d' (off p (32 * j)) cs[j] := fun d' hd' ↦
    TCoordAt.child hin hp (fun q hq hs ↦ (hd' q ⟨hq, hs⟩).trans (same H (F.c q hq hs))) hj
  have own : ∀ {a}, ¬ (pm rt Sf σ m gv r0).Src a → ¬ σ1.own a := fun hn ho ↦ hn (H.own ho)
  -- a block
  have blk : ∀ b ∈ blG g, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ GotApart b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (pm rt Sf σ m gv r0).Src a ∧ ¬ σ1.own a := fun b hb ↦ by
    have hl := H.block hb
    have h0 : 0 < b.2 := by
      unfold blG vblk at hb
      split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.mp hb
        show 0 < 48 * _
        omega
    refine ⟨h0, ?_, fun l hl' i hi hr ↦ (H.block_byte ⟨b, hb, hr⟩).2.2.1 l hl' i hi rfl, fun a ha ↦ ⟨(H.block_byte ⟨b, hb, ha⟩).2.2.2, (H.block_byte ⟨b, hb, ha⟩).2.1⟩⟩
    have := (H.apart.2.2 b hl).2.2.2.2.2
    unfold NoWrap
    omega
  have gob : ∀ {b}, Given (pm rt Sf σ m gv r0) b → OffStack d (S + 112 * cs[j].height) b.1 b.2 ∧ (∀ i < b.2, ¬ σ1.own (off b.1 i)) ∧ GotApart b.1 b.2 := fun {b} q ↦
    ⟨off_stack C hsp hSc q.pos q.nw fun a ha ↦ (q.byte a ha).2, fun i hi ↦ own (q.byte _ (inRange_base hi)).1, q.got⟩
  have apb : ∀ {b}, Given (pm rt Sf σ m gv r0) b → ∀ b' ∈ blG g, Apart b.1 b.2 b'.1 b'.2 := fun {b} q b' hb' ↦ by
    obtain ⟨b0, b1, -, b3⟩ := blk b' hb'
    exact apart_of_disjoint q.nw b1 q.pos b0 fun a h1 h2 ↦ (q.byte a h1).1 (b3 a h2).1
  have rok : ∀ r ∈ pushTermsRodata, ∀ i < r.2, d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
    same H (F.ro r hr _ (inRange_base hi))
  refine ⟨.of (by rw [hsp]; exact C.al) H.df, H.rtPre C hsp hSc, by rw [rdi]; exact crd _ fun _ _ ↦ rfl, ?_, by rw [rdi]; exact crd, ?_, by rw [rdx]; exact hpub,
    fun s hs ↦ hpl s (publics_sub (List.getElem_mem hj) hs), by rw [rcx]; exact ht, by rw [rcx]; exact hc, ?_, by rw [r8]; exact hk, ⟨fun i hi ↦ ?_, htab.2⟩, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    fun a ⟨ha, hs⟩ ↦ ?_⟩
  · rw [rdi]
    show (off p (32 * j)).toNat + 32 ≤ 2 ^ 64
    omega
  · rw [rsi]
    intro i hi
    exact (same H (F.w (reg m .rsi + BitVec.ofNat 64 i) (inRange_base (by rw [eBytes_length] at hi; exact hi)))).trans (hw i hi)
  · rcases Nat.eq_zero_or_pos (g 30).toNat with h0 | h0
    · exact .inl h0
    · refine .inr (H.block ?_)
      unfold blG
      rw [vblk_pos h0]
      exact List.mem_singleton_self _
  · exact (rok (addrOf pushTermsTable.1, 16) (.head _) i hi).trans (htab.1 i hi)
  · exact ProverX64V3Clmul.Shim.Start.RHintVecDrop.relJt_congr (fun i hi ↦ rok (jumpTableRegion pushTermsJT pushTermsArms) (.tail _ (.head _)) i hi) hjt
  · rw [rcx, rsi, r8]
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact gob (G b (List.mem_append_left _ hb))
    · obtain ⟨b0, b1, b2, b3⟩ := blk b hb
      exact ⟨off_stack C hsp hSc b0 b1 fun a ha hs ↦ (C.stack_byte hs).2.1 (b3 a ha).1, fun i hi ↦ (b3 _ (inRange_base hi)).2, b2⟩
  · rw [rcx, rsi, r8]
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp h2).1, ?_, fun b hb b' hb' ↦ apb (G b (List.mem_append_left _ hb)) b' hb'⟩
    unfold bufBlock
    split
    · exact .nil
    · exact List.pairwise_singleton _ _
  · exact fun b hb ↦ gob (G b (List.mem_append_right _ hb))
  · rw [rcx, rsi, r8]
    intro t ht b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h4 t ht b (List.mem_append_left _ hb)
    · exact apb (G t (List.mem_append_right _ ht)) b hb
  · obtain ⟨-, a2, a3, a4⟩ := F.c a ha hs
    refine ⟨own a2, fun hs ↦ a4 (C.callee_stack hsp hSc hs), ?_, ?_, fun hb ↦ a2 (H.block_byte (buf_mem hb)).2.2.2⟩
    · rw [rcx]
      exact fun hr ↦ a3 (.inr ⟨(reg m .rcx, 24), .head _, hr⟩)
    · rw [r8]
      exact fun hr ↦ a3 (.inr ⟨(reg m .r8, 24), .tail _ (.head _), hr⟩)

end

end

#guard_axioms child_pre

end ProverAsm.Bus.X64.LeafFns.Push
