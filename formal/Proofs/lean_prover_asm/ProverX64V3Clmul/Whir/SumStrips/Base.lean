module

public import ProverX64V3Clmul.Whir.SumStrips.Checks
public import ProverX64V3Clmul.Whir.SumStrips.Contract
public import ProverX64V3Clmul.Whir.RunReplica.Run

/-!
# The sparse transform's second pass: a claim's segments as calls

A claim's walk has five segments, which its four calls of the allocator end. Each is walked as a call of its own (`FnWalk`), entered at the memory that the
segment starts with.

- `Fixs`, `Ownb`, `CX`: the bytes that a claim only reads, those that it owns with the blocks `bs`, and a segment from memory `d`. `Clm`: what the claim finds at
  its entry. `Sg`: what a segment starts with; `Clm.ok`: it is a call's entry.
- `Gj`, `conOk`: the constants. `srcAt`: the job's data in later memory.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_ofNat_of toNat_off mul64 add64)
open ProverX64V3Clmul.Whir.RunReplica (reg_of reg_sub)

@[expose] public section

def Fixs [Kraken.Labels] (A : SumAt) (D : SumData) (q : BitVec 64) : Prop := sumRd A D q ∨ ∃ l ∈ ["malloc", "free", "memcpy"], InRange (gotAddr l) 8 q
def Ownb (A : SumAt) (D : SumData) (c : Claim) (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := sumW A D c q ∨ InWords bs q

/-- A segment from memory `d`, holding the blocks `bs`. -/
abbrev CX [Kraken.Labels] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Fx :=
  ⟨{ m with dmem := d }, S, Fixs A D, Ownb A D c bs⟩

/-- **What a claim finds at its entry.** -/
structure Clm [Kraken.Labels] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) : Prop where
  inv : SumInv A D m.dmem
  gap : GotApart A.kept (24 * D.keep)
  got : ∀ l ∈ ["malloc", "free", "memcpy"], WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  lt : c.start < c.stop
  le : c.stop ≤ 64
  stk : StackOk m S
  room : 368 ≤ S
  h16 : (rspOf m).toNat % 16 = 8
  df : m.df = false
  off : ∀ p, scratchRet m S p → ¬ (sumBytes A D p ∨ HeapGot p)
  rdi : reg m .rdi = A.env
  rsi : reg m .rsi = BitVec.ofNat 64 c.start
  rdx : reg m .rdx = BitVec.ofNat 64 c.stop

/-- **What a segment starts with**: the claim's own bytes are data memory, what it reads is as at its entry, and its blocks are apart from all that. -/
structure Sg [Kraken.Labels] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  fix : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q
  stk : ∀ q, scratchRet m S q → (d.get? q).isSome
  out : ∀ q, sumW A D c q → (d.get? q).isSome
  blk : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ (∀ q, InRange b.1 b.2 q → (d.get? q).isSome ∧ ¬ Fixs A D q ∧ ¬ sumW A D c q ∧ ¬ scratchRet m S q)
  pos : ∀ b ∈ bs, 0 < b.2
  apart : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2

/-- The elements of a buffer. -/
abbrev El (D : SumData) : Nat := D.rows * 16

/-- **The constants.** -/
def Gj [Kraken.Labels] (A : SumAt) (D : SumData) : Nat → BitVec 64
  | 18 => gotAddr "malloc"
  | 19 => gotAddr "free"
  | 20 => gotAddr "memcpy"
  | 21 => A.env
  | 22 => A.rowsP
  | 23 => A.stripP
  | 24 => A.occV
  | 25 => A.stageV
  | 26 => A.keepP
  | 27 => A.kP
  | 28 => A.lay
  | 29 => A.repP
  | 30 => A.keptP
  | 31 => A.winP
  | 32 => addrOf ".LCPI689_0"
  | 33 => addrOf ".LCPI689_1"
  | 34 => addrOf ".LCPI689_2"
  | 35 => BitVec.ofNat 64 D.rows
  | 36 => BitVec.ofNat 64 16
  | 37 => BitVec.ofNat 64 (2 ^ D.R)
  | 38 => A.kept
  | 39 => BitVec.ofNat 64 1024
  | _ => 0

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

theorem sumW_kept {q : BitVec 64} (h : sumW A D c q) : InRange A.kept (24 * D.keep) q := h.1

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem got_mem {l : Label} (hl : l ∈ ["malloc", "free", "memcpy"]) : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- What a claim only reads is none of its strips. -/
theorem Clm.fix_out (h : Clm A D c m S) {q : BitVec 64} (hq : Fixs A D q) : ¬ InRange A.kept (24 * D.keep) q := by
  intro hk
  rcases hq with hq | ⟨l, hl, hq⟩
  · exact h.inv.apart q hk hq
  · have hN := (h.got l hl).2
    have := (inRange_iff hN).1 hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
    exact h.gap l (got_mem hl).1 i hi hk

theorem Clm.fix_stk (h : Clm A D c m S) {q : BitVec 64} (hs : scratchRet m S q) : ¬ Fixs A D q ∧ ¬ sumW A D c q := by
  refine ⟨fun hq ↦ h.off q hs ?_, fun hq ↦ h.off q hs (.inl (.inr (sumW_kept hq)))⟩
  rcases hq with hq | ⟨l, hl, hq⟩
  · exact .inl (.inl hq)
  · exact .inr ⟨l, (got_mem hl).1, (got_mem hl).2, hq⟩

/-- **A segment is a call's entry.** -/
theorem Clm.ok (h : Clm A D c m S) (hs : Sg A D c m S bs d) (hm : ∀ q, Fixs A D q → (m.dmem.get? q).isSome) : Ok 368 (CX A D c m S bs d) where
  stk := ⟨h.stk.1, h.stk.2.1, fun i hi ↦ hs.stk _ (by
    have e := toNat_off (a := rspOf m - BitVec.ofNat 64 S) (n := S + 8) (i := i) (by
      have := h.stk.1; have := h.stk.2.1
      unfold NoWrap; rw [ChunkWalk.toNat_sub h.stk.1]; omega) hi
    show InRange _ _ _
    rw [inRange_iff (by have := h.stk.1; have := h.stk.2.1; rw [ChunkWalk.toNat_sub h.stk.1]; omega)]
    have e' : (rspOf { m with dmem := d } - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m - BitVec.ofNat 64 S).toNat + i := e
    have hi : i < S + 8 := hi
    show _ ≤ _ ∧ _ < _ + (S + 8)
    rw [e']; omega)⟩
  room := h.room
  df := h.df
  off := fun q hq ↦ ⟨(h.fix_stk hq).1, fun ho ↦ ho.elim (h.fix_stk hq).2 fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).2.2.2 hq⟩
  apart := fun q hq ho ↦ ho.elim (fun hw ↦ h.fix_out hq (sumW_kept hw)) fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).2.1 hq
  fixMap := fun q hq ↦ by show (d.get? q).isSome; rw [hs.fix q hq]; exact hm q hq
  ownMap := fun q hq ↦ hq.elim (hs.out q) fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).1

/-- **The bases of the cuts' regions are bytes that the claim reads.** -/
theorem conOk (h : Clm A D c m S) : ConOk (CX A D c m S bs d) L (Gj A D) := by
  have pl := h.inv.place
  have W : ∀ a ∈ [A.rowsP, A.stripP, A.keepP, A.kP, A.repP, A.keptP, A.winP, A.kl], Reg (Fixs A D) a 8 := fun a ha ↦
    reg_of (pl.words a ha) (by decide) fun q hq ↦ .inl (.inr (.inl ⟨a, ha, hq⟩))
  have T : ∀ l ∈ ["malloc", "free", "memcpy"], Reg (Fixs A D) (gotAddr l) 8 := fun l hl ↦ reg_of (h.got l hl).2 (by decide) fun q hq ↦ .inr ⟨l, hl, hq⟩
  intro r hr
  rw [show L.ro = [(21, 80), (22, 8), (23, 8), (29, 8), (30, 8), (31, 8), (32, 32), (33, 32), (34, 8), (18, 8), (19, 8), (20, 8)] from rfl] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, (show _ < 40 by decide), ?_⟩
  · exact reg_of pl.env (by decide) fun q hq ↦ .inl (.inl hq)
  · exact W A.rowsP (by simp)
  · exact W A.stripP (by simp)
  · exact W A.repP (by simp)
  · exact W A.keptP (by simp)
  · exact W A.winP (by simp)
  · exact reg_of pl.over.1 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  · exact reg_of pl.over.2.1 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
  · exact reg_of pl.over.2.2 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))
  · exact T "malloc" (by simp)
  · exact T "free" (by simp)
  · exact T "memcpy" (by simp)

omit [Kraken.Labels] in
/-- An element of a strip lies in `stage`. -/
theorem at_lt (f : D.Fit) {w t e : Nat} (hw : w < D.occ.size) (ht : t < 64) (he : e < 16) : D.at' w t e < D.stage.size := by
  have hp := Nat.two_pow_pos D.k
  have h1 : w / 2 ^ D.k < 2 ^ D.R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; rw [f.occ] at hw; exact hw)
  have h2 : w % 2 ^ D.k < 2 ^ D.k := Nat.mod_lt _ hp
  have h3 : t * 2 ^ D.k + 2 ^ D.k ≤ 64 * 2 ^ D.k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  have h4 : w / 2 ^ D.k * (2 ^ D.k * 1024) + 2 ^ D.k * 1024 ≤ 2 ^ D.R * (2 ^ D.k * 1024) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  rw [f.stage]
  show w / 2 ^ D.k * (2 ^ D.k * 1024) + (t * 2 ^ D.k + w % 2 ^ D.k) * 16 + e < _
  generalize w / 2 ^ D.k * (2 ^ D.k * 1024) = X at h4 ⊢
  generalize 2 ^ D.R * (2 ^ D.k * 1024) = Y at h4 ⊢
  generalize t * 2 ^ D.k = Z at h3 ⊢
  omega

/-- **The job's data in later memory.** -/
theorem srcAt (f : D.Fit) (pl : SumPlace A D) {d' : DataMem} (h : SumSrc A D d) (hs : ∀ q, sumRd A D q → d'.get? q = d.get? q) : SumSrc A D d' := by
  have rg : ∀ {X : BitVec 64 → Prop} {b : BitVec 64} {N o n : Nat}, NoWrap b N → o + n ≤ N → (∀ q, InRange b N q → X q) → ∀ i < n,
      X (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {X b N o n} hN ho hX i hi ↦ by
    refine hX _ ?_
    unfold NoWrap at hN
    rw [add_ofNat_add, inRange_iff hN, toNat_off hN (by omega)]; omega
  have rg0 : ∀ {X : BitVec 64 → Prop} {b : BitVec 64} {N n : Nat}, NoWrap b N → n ≤ N → (∀ q, InRange b N q → X q) → ∀ i < n, X (b + BitVec.ofNat 64 i) :=
    fun {X b N n} hN ho hX i hi ↦ hX _ (by rw [inRange_iff hN, toNat_off hN (by omega)]; omega)
  have hW : ∀ a ∈ [A.rowsP, A.stripP, A.keepP, A.kP, A.repP, A.keptP, A.winP, A.kl], ∀ q, InRange a 8 q → sumRd A D q := fun a ha q hq ↦ .inr (.inl ⟨a, ha, hq⟩)
  have hV : ∀ a ∈ [A.occV, A.stageV, A.lay, A.planV, A.endsV], ∀ q, InRange a 24 q → sumRd A D q := fun a ha q hq ↦ .inr (.inr (.inl ⟨a, ha, hq⟩))
  have sub : ∀ q ∈ [(A.occV, A.occB, D.occ.size), (A.stageV, A.stageB, D.stage.size), (A.planV, A.planB, D.steps.flatten.length),
      (A.endsV, A.endsB, D.steps.length + 1)], q.1 ∈ [A.occV, A.stageV, A.lay, A.planV, A.endsV] := by simp
  have subW : ∀ q ∈ [(A.rowsP, 2 ^ D.k), (A.stripP, 16), (A.keepP, 2 ^ D.k * 1024), (A.kP, D.k), (A.repP, 2 ^ D.R), (A.keptP, A.kept.toNat), (A.winP, 1024),
      (A.kl, D.k)], q.1 ∈ [A.rowsP, A.stripP, A.keepP, A.kP, A.repP, A.keptP, A.winP, A.kl] := by simp
  have hL : A.lay ∈ [A.occV, A.stageV, A.lay, A.planV, A.endsV] := by simp
  refine ⟨fun i v hv ↦ (h.env i v hv).of_agree fun j hj ↦ hs _ (rg pl.env ?_ (fun q hq ↦ .inl hq) j hj),
    fun q hq ↦ (h.nums q hq).of_agree fun j hj ↦ hs _ (rg0 (pl.words _ (subW q hq)) (Nat.le_refl _) (hW _ (subW q hq)) j hj),
    fun q hq ↦ ⟨fun i hi ↦ ?_, (h.vecs q hq).2.1.of_agree fun j hj ↦ hs _ (rg (pl.vecs _ (sub q hq)) (by decide) (hV _ (sub q hq)) j hj),
      (h.vecs q hq).2.2.of_agree fun j hj ↦ hs _ (rg (pl.vecs _ (sub q hq)) (by decide) (hV _ (sub q hq)) j hj)⟩,
    ⟨h.lay.1.of_agree fun j hj ↦ hs _ (rg0 (pl.vecs _ hL) (by decide) (hV _ hL) j hj),
      h.lay.2.1.of_agree fun j hj ↦ hs _ (rg (pl.vecs _ hL) (by decide) (hV _ hL) j hj),
      h.lay.2.2.of_agree fun j hj ↦ hs _ (rg (pl.vecs _ hL) (by decide) (hV _ hL) j hj)⟩,
    fun i hi ↦ (hs _ (rg0 pl.occ (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inl hq)))) i (by simpa using hi))).trans (h.occ i hi),
    fun i hi ↦ ?_, fun w hw ho t ht e he i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ (h.ends i hi).of_agree fun j hj ↦
      hs _ (rg pl.ends (by omega) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) j hj),
    ⟨fun i hi ↦ ?_, h.tab.2⟩, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hv
    have : i < 10 := hl
    omega
  · rw [hs _ (rg0 (pl.vecs _ (sub q hq)) (Nat.le_refl _) (hV _ (sub q hq)) i hi)]; exact (h.vecs q hq).1 i hi
  · rw [hs _ (rg0 pl.stage (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))) i hi)]; exact h.stageMap i hi
  · have h1 := at_lt f hw ht he
    have hi' : i < 24 := by rwa [ChunkWalk.length_eBytes] at hi
    exact (hs _ (rg pl.stage (n := 24) (by omega) (fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))) i hi')).trans (h.stage w hw ho t ht e he i hi)
  · have hi' := hi
    rw [RunReplica.planBytes_length] at hi'
    exact (hs _ (rg0 pl.plan (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))) i hi')).trans (h.plan i hi)
  · exact (hs _ (rg0 (RunReplica.tabN h.tab).1 (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))) i hi)).trans (h.tab.1 i hi)
  · exact (hs _ (rg0 pl.over.1 (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))) i hi)).trans (h.over.1 i hi)
  · exact (hs _ (rg0 pl.over.2.1 (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))) i hi)).trans (h.over.2.1 i hi)
  · exact (hs _ (rg0 pl.over.2.2 (Nat.le_refl _) (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))))) i hi)).trans (h.over.2.2 i hi)

end

end

end ProverX64V3Clmul.Whir.SumStrips
