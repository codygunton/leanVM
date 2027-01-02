module

public import ProverAsm.Bus.X64.Table.Prove.CutState
public import ProverAsm.Bus.X64.BodyKit.Walk
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The entry of `table_sumcheck::prove`, as the steps of its body take it (x86-64)

- `Entry.home`: the precondition of the contract gives `Home`. The body writes the 24 bytes of the result and the transcript's, but the proof's block, which a callee may take.
- `Entry.ro`: no code of the call writes its inputs (`inputs`: the tables' inputs, their buffers, the bus's point) or its constants (`consts`).
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (psSize vecSize)
open ProverAsm.Commit.X64 ProverAsm.Bus.X64.BodyKit

@[expose] public section

/-- The local area of `table_sumcheck::prove`, whose word `o` is `tf m0 o`. -/
@[reducible] instance area : LocalArea := ⟨3840, rfl⟩

/-- **What the body writes besides its frame and the blocks that it holds**: the result's bytes, the transcript's, the openings' blocks. -/
def ownWrites (c : TCall) : List (BitVec 64 × Nat) :=
  (reg c.m0 .rdi, 24) :: (reg c.m0 .r8, psSize) :: (c.a.ps.heap.openings.block vecSize ++ c.a.ps.heap.slots.flatMap (·.block 1))

/-- **The inputs**: the six tables' records, the bus's point, the tables' buffers. -/
def inputs (c : TCall) : List (BitVec 64 × Nat) :=
  [(reg c.m0 .rsi, 6 * tableInputBytes), (reg c.m0 .rdx, 24 * c.a.zeta.length)] ++ (c.a.bufs.zip c.a.ts).flatMap fun bt ↦ bt.1.regions bt.2

/-- **The constants**: the `tls_index`es, the tables, the vtables, Keccak's round constants. -/
def consts [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions tableRodata ++ vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

end

public section

section
variable {d : DataMem} {p : BitVec 64}

theorem bytes_mapped {bs : List UInt8} (h : BytesAt d p bs) {n : Nat} (hn : n = bs.length) : Mapped d p n := fun i hi ↦ by rw [h i (hn ▸ hi)]; rfl

theorem usize_mapped {n : Nat} (h : UsizeAt d p n) : Mapped d p 8 := bytes_mapped h.2 rfl

theorem mapped_add {n k : Nat} (h1 : Mapped d p n) (h2 : Mapped d (off p n) k) : Mapped d p (n + k) := fun i hi ↦ by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

theorem mapped_cong {q : BitVec 64} {n k : Nat} (h : Mapped d p n) (hq : p = q) (hn : n = k) : Mapped d q k := hq ▸ hn ▸ h

theorem E_len (x : LeanVM.Parameters.E) : x.toBytes.length = 24 := rfl

theorem flat_len {α : Type} (f : α → List UInt8) (n : Nat) (hf : ∀ x, (f x).length = n) : ∀ xs : List α, n * xs.length = (xs.flatMap f).length
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, List.length_append, hf, List.length_cons, Nat.mul_succ, flat_len f n hf xs, Nat.add_comm]

theorem es_mapped {xs : List LeanVM.Parameters.E} (h : EsAt d p xs) : Mapped d p (24 * xs.length) := bytes_mapped h.2 (flat_len _ 24 (fun _ ↦ rfl) xs)

theorem off_off (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem vec_mapped {q : BitVec 64} {n : Nat} (h : VecAt d p q n) : Mapped d p 24 := by
  obtain ⟨_, h1, h2, h3, -⟩ := h
  exact mapped_add (mapped_add (usize_mapped h1) (usize_mapped h2)) (usize_mapped h3)

/-- Rows of `k` bytes, each data memory. -/
theorem rows_mapped {k : Nat} : ∀ n : Nat, (∀ i < n, Mapped d (off p (k * i)) k) → Mapped d p (k * n)
  | 0, _ => fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | n + 1, h => mapped_add (rows_mapped n fun i hi ↦ h i (by omega)) (h n (by omega))

/-- **A table's input is data memory**: the record and its buffers. -/
theorem input_mapped {b : TableInputBufs} {t : TableInputData} (h : TableInputAt d p b t) : Mapped d p tableInputBytes ∧ ∀ r ∈ b.regions t, Mapped d r.1 r.2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, ⟨h6, h7, -, -, h8⟩, h9⟩ := h
  refine ⟨mapped_add (mapped_add (mapped_add (mapped_add (mapped_add (vec_mapped h1) (vec_mapped h3)) (bytes_mapped (n := 24) h5 (E_len _).symm)) (usize_mapped h6)) (usize_mapped h7)) (usize_mapped h9), fun r hr ↦ ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact es_mapped h2
  rcases List.mem_cons.mp hr with rfl | hr
  · refine rows_mapped _ fun i hi ↦ ?_
    obtain ⟨a1, a2, a3⟩ := h4.2 i hi
    refine mapped_add (mapped_add (usize_mapped a1) (n := 8) (k := 8) ?_) (bytes_mapped (n := 24) (bs := t.prods[i].2.2.toBytes) ?_ (E_len _).symm)
    · rw [off_off]; exact usize_mapped a2
    · rw [off_off]; exact a3
  rcases List.mem_cons.mp hr with rfl | hr
  · refine rows_mapped _ fun i hi ↦ ?_
    obtain ⟨a1, a2, -⟩ := h8.2.2 i hi
    refine mapped_add (n := 8) (k := 8) (usize_mapped a1) ?_
    rw [off_off]; exact usize_mapped a2
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < t.cols.length := by rw [List.length_zip] at hi; omega
    have hc : i < b.cols.length := by rw [List.length_zip] at hi; omega
    have := (h8.2.2 i hi').2.2.2.2.2
    rw [List.getElem_zip]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
    exact bytes_mapped this (flat_len _ 8 (fun _ ↦ rfl) _)

end

section
variable [Kraken.Labels] {c : TCall}

omit [Kraken.Labels] in
/-- The bytes that the call may write are those that the body writes and the proof's block. -/
theorem ownWrites_perm : (ownWrites c ++ c.a.ps.proofBlock).Perm (c.a.written c.m0) := by
  show (_ :: _ :: ((_ ++ _) ++ _)).Perm (_ :: _ :: ((_ ++ _) ++ _))
  refine .cons _ (.cons _ ?_)
  rw [List.append_assoc (c.a.ps.heap.proof.block 1)]
  exact List.perm_append_comm

omit [Kraken.Labels] in
/-- A byte of a region. -/
theorem in_of {l l' : List (BitVec 64 × Nat)} (h : ∀ r ∈ l, r ∈ l') {q : BitVec 64} : InRegions l q → InRegions l' q := fun ⟨r, hr, hq⟩ ↦ ⟨r, h r hr, hq⟩

section
variable (h : Entry c)

/-- The regions that the call may write, with `IN_TASK`'s byte. -/
abbrev rwAll (c : TCall) : List (BitVec 64 × Nat) := c.a.regions c.m0 ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)]

omit [Kraken.Labels] in
theorem own_written : ∀ r ∈ ownWrites c ++ c.a.ps.proofBlock, r ∈ c.a.written c.m0 := fun _ hr ↦ ownWrites_perm.mem_iff.mp hr

theorem own_rw : ∀ r ∈ ownWrites c ++ c.a.ps.proofBlock, r ∈ rwAll c := fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (own_written r hr)))

theorem task_in : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ rwAll c := List.mem_append_right _ List.mem_cons_self

include h

/-- What the contract's regions are. -/
theorem Entry.regions : RegionsRo c.σ c.m0 c.S (rwAll c) consts := by
  have := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rwa [h.tbs] at this

theorem Entry.scratches : ScratchPre c.T c.sc (rwAll c ++ consts) := by
  have := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rwa [h.tbs] at this

theorem Entry.shared : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (rwAll c ++ consts) c.m0 consts := by
  have := h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rwa [h.tbs] at this

/-- No byte of a region is one that the pool or its threads write. -/
theorem Entry.off_pool {q : BitVec 64} (hq : InRegions (rwAll c ++ consts) q) : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ (2 ≤ c.T → ¬ LateMem c.σ c.T c.sc.tbs q) := by
  have key := fun hx ↦ (h.shared.2.2.2.1 q hx).2.2.2 (in_of (fun _ hr ↦ List.mem_append_right _ hr) hq)
  refine ⟨fun hx ↦ key (.inl (.inl hx)), fun hT hx ↦ key (.inr ?_)⟩
  rcases hx with hx | ⟨i, -, hi, hx⟩
  · exact .inr ⟨hT, hx⟩
  · exact .inl ⟨i, hi, .inr hx⟩

theorem Entry.scr_stack : ∀ q, InRegions (c.sc.regions c.T) q → ¬ scratchRet c.m0 c.S q := fun _ ⟨r, hr, hq⟩ ↦
  Fragment.not_scratchRet_of_offStack h.pre.2.2.1.1 (h.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr) hq

/-- **The entry as the body's steps take it.** -/
theorem Entry.home (hS : 3952 ≤ c.S) : Home c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) (c.a.written c.m0) c.m0 := by
  have R := h.regions
  have SH := h.shared
  obtain ⟨-, h1, h2, h3, h4, -, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, -, -, -, -, h10⟩ := h.pre
  rw [h.tbs] at h10
  have hall : ∀ r ∈ ownWrites c ++ c.a.ps.proofBlock, r ∈ rwAll c ++ consts := fun r hr ↦ List.mem_append_left _ (own_rw r hr)
  have hpw1 := (List.pairwise_append.mp R.pw).1
  have hpw2 := (ownWrites_perm.pairwise_iff fun h ↦ Apart.symm h).mpr (List.pairwise_append.mp (List.pairwise_append.mp hpw1).1).1
  have hself : InRange (c.tb + addrOf inTaskDtpoffLabel) 1 (c.tb + addrOf inTaskDtpoffLabel) := by unfold InRange; rw [BitVec.sub_self]; decide
  have htask : InRegions (rwAll c) (c.tb + addrOf inTaskDtpoffLabel) := ⟨_, task_in, hself⟩
  have inl : ∀ {q}, InRegions (c.sc.regions c.T ++ (ownWrites c ++ c.a.ps.proofBlock)) q → InRegions (c.sc.regions c.T ++ (rwAll c ++ consts)) q := in_of fun r hr ↦
    List.mem_append.mpr ((List.mem_append.mp hr).imp_right (hall r))
  have hpsm := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped h5.1
  have htr := R.entry (List.mem_append_left _ task_in)
  have h0 := htr.2.1 0 Nat.one_pos
  rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  have hm := h10.1 0 Nat.one_pos
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm
  exact {
    rt := h2
    room := hS
    align := h1
    ready := h3
    live := fun b hb ↦ (h5.1.2.1.2.1 b hb).1
    written := fun q ↦ ⟨in_of own_written, in_of fun r hr ↦ ownWrites_perm.mem_iff.mpr hr⟩
    rwMap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h4
      · refine hpsm r ?_
        rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ ?_
          unfold TranscriptTier.PsHeap.blocks
          rw [List.append_assoc]
          exact List.mem_append_right _ hr
    regs := fun r hr ↦ R.entry (hall r hr)
    apart := fun r hr b hb ↦ (List.pairwise_append.mp hpw2).2.2 r hr b hb
    scr := fun q hq hx ↦ h.scratches q hq (in_of hall hx)
    scrStack := h.scr_stack
    shared := fun q hq ↦ let ⟨a1, a2, _, a4⟩ := SH.2.2.2.1 q hq; ⟨a1, a2, fun hx ↦ a4 (inl hx)⟩
    got := fun q hq ↦ (SH.2.2.2.1 q hq).2.2.1
    wraps := ⟨SH.2.1, SH.2.2.1⟩
    threadRo := fun hT q hq ↦ by
      obtain ⟨a1, a2, a3, a4, a5⟩ := SH.2.2.2.2.1 hT q hq
      refine ⟨a1, a2, a3, fun ⟨r, hr, hx⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ a4 ⟨r, hr, hx⟩) fun hr ↦ ?_⟩
      exact R.not_ro (own_rw r hr) hx (a5 r (hall r hr) hx)
    start := SH.2.2.2.2.2
    task0 := h10
    taskMap := hm
    taskOwn := h0
    taskOff := by
      refine ⟨Fragment.not_scratchRet_of_offStack h2.1 htr.1 hself, fun ⟨r, hr, hx⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ h.scratches _ ⟨r, hr, hx⟩ (in_of (fun _ hr ↦ List.mem_append_left _ hr) htask)) fun hr ↦ ?_⟩
      have hr' := List.mem_append_left ([(reg c.m0 .rsi, 6 * tableInputBytes), (reg c.m0 .rdx, 24 * c.a.zeta.length)] ++ (c.a.bufs.zip c.a.ts).flatMap fun bt ↦ bt.1.regions bt.2) (own_written r hr)
      rw [← List.append_assoc] at hr'
      exact not_both_of_apart ((List.pairwise_append.mp R.pw).2.2 r hr' _ (List.mem_singleton_self _)) (R.entry (hall r hr)).1.1 htr.1.1 hx hself
    taskPool := h.off_pool (in_of (fun _ hr ↦ List.mem_append_left _ hr) htask) }

/-- **No code of the call writes the inputs or the constants.** -/
theorem Entry.ro : RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 (inputs c ++ consts) := by
  have R := h.regions
  have hreg : c.a.regions c.m0 = c.a.written c.m0 ++ inputs c := List.append_assoc ..
  have hsub : ∀ r ∈ inputs c ++ consts, r ∈ rwAll c ++ consts := fun r hr ↦ List.mem_append.mpr ((List.mem_append.mp hr).imp_left fun hr ↦ List.mem_append_left _ (by rw [hreg]; exact List.mem_append_right _ hr))
  have cross : ∀ r ∈ inputs c ++ consts, ∀ r' ∈ c.a.written c.m0 ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)], Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' ↦ by
    have hr2 : r' ∈ rwAll c := List.mem_append.mpr ((List.mem_append.mp hr').imp_left fun hx ↦ by rw [hreg]; exact List.mem_append_left _ hx)
    rcases List.mem_append.mp hr with hr | hr
    · have hpw := R.pw
      unfold rwAll at hpw
      rw [hreg] at hpw
      rcases List.mem_append.mp hr' with hx | hx
      · exact Apart.symm ((List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 r' hx r hr)
      · exact (List.pairwise_append.mp hpw).2.2 r (List.mem_append_right _ hr) r' hx
    · exact R.cross hr hr2
  have offW : ∀ q, InRegions (inputs c ++ consts) q → ¬ InRegions (c.a.written c.m0 ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)]) q := fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ ↦
    not_both_of_apart (cross r hr r' hr') (R.entry (hsub r hr)).1.1 (R.entry (List.mem_append_left _ (List.mem_append.mpr ((List.mem_append.mp hr').imp_left fun hx ↦ by rw [hreg]; exact List.mem_append_left _ hx)))).1.1 hq hq'
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ (R.entry (hsub r hr)).1, fun q hq ↦ ⟨?_, ?_, h.off_pool (in_of hsub hq), fun e ↦ ?_⟩⟩
  · obtain ⟨-, -, -, -, -, a1, a2, a3, -, -, -, a4, -, -, -, -, -, a5, -⟩ := h.pre
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact mapped_cong (rows_mapped 6 fun i hi ↦ (input_mapped (a3 i hi)).1) rfl (Nat.mul_comm _ _)
        · obtain rfl := List.mem_singleton.mp hr
          exact es_mapped a4
      · obtain ⟨bt, hbt, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbt
        have hi6 : i < 6 := by rw [List.length_zip, a1, a2] at hi; omega
        have := (input_mapped (a3 i hi6)).2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        rw [List.getElem_zip] at hr
        exact this r hr
    · refine (a5 r ?_).1
      unfold consts at hr
      simp only [List.mem_append, busShared, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
  · obtain ⟨r, hr, hq⟩ := hq
    have := (R.entry (hsub r hr)).2.1 _ hq
    rwa [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · intro ⟨r, hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h.scratches q ⟨r, hr, hx⟩ (in_of hsub hq)
    · exact offW q hq ⟨r, List.mem_append_left _ (own_written r hr), hx⟩
  · exact offW q hq ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by rw [e]; unfold InRange; rw [BitVec.sub_self]; exact Nat.one_pos⟩

end

#guard_axioms Entry.home
#guard_axioms Entry.ro

end

end

end ProverAsm.Bus.X64.Table.Prove
