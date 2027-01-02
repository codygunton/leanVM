module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Alloc
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.TaskRun
import ProverAsm.Heavy

/-!
# The claim's body, from its slot to its return (x86-64)

- `Slt`: the worker's slot in memory `d`, its three blocks in the claim's hands. `Jin`: what the claim reads of the job there.
- `Cl.body` (`75 →` the return): the claim's tasks on the slot's sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.FieldE (F192 F192Unreduced)

@[expose] public section

/-- **The worker's slot** at `sl` in memory `d`: its words, and its blocks, which the claim reads and writes, off its stack, off what it reads of the job, off the slot and apart. -/
structure Slt [Host] (S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (sl p1 p2 p3 : BitVec 64) (d : DataMem) : Prop where
  wd : ∀ j < 9, wordAt d (sl + BitVec.ofNat 64 (8 * j)) = slW p1 p2 p3 j
  map : Mapped d sl 72
  nw : NoWrap sl 72
  rd : ∀ q, InRange sl 72 q → AllocRd S R W m0 bs q ∧ ¬ scratchRet m0 S q
  blk : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], Mapped d b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧
    ∀ q, InRange b.1 b.2 q → AllocRd S R W m0 bs q ∧ AllocWr S W m0 bs q ∧ ¬ scratchRet m0 S q ∧ ¬ (R q ∨ HeapGot q) ∧ ¬ InRange sl 72 q
  pw : [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)].Pairwise fun a b ↦ ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q
  al : p1.toNat % 16 = 0

/-- **What the claim reads of the job** in memory `d`, `e` the job's memory at the dispatch's start. -/
structure Jin [Kraken.Labels] (rt : Runtime) (S S' : Nat) (E : PartEnv) (M : PartModel) (R : BitVec 64 → Prop) (e d : DataMem) : Prop where
  inp : PartIn rt S S' E M e
  sub : ∀ q, PartRd E M q → R q
  eq : ∀ q, PartRd E M q → d.get? q = e.get? q

/-- The body's places: the frame and the slot's blocks. -/
abbrev layOf (m0 : MachineData) (p1 p2 p3 : BitVec 64) : Lay := ⟨frm m0, p1, p2, p3⟩

end

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs : List (BitVec 64 × Nat)} {sl p1 p2 p3 : BitVec 64} {d e : DataMem} {E : PartEnv} {M : PartModel}

local notation "𝒞" => Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)

omit [Host] in
theorem wordAt_congr' {x : BitVec 64} {d d' : DataMem} (h : ∀ i < 8, d'.get? (x + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : wordAt d' x = wordAt d x := by
  unfold wordAt
  rw [wordOf_congr h]

/-- A byte of a place, as a byte of the stack or of a block. -/
theorem Cl.loc (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) {q : BitVec 64} (h : (layOf m0 p1 p2 p3).Loc S' q) :
    Lo S' m0 q ∨ ∃ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], InRange b.1 b.2 q := by
  obtain ⟨-, h1, h2, -⟩ := c.geo
  have hb : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], b.1.toNat ≤ q.toNat → q.toNat < b.1.toNat + b.2 → InRange b.1 b.2 q := fun b hb h3 h4 ↦
    (Sym.inRange_iff (Nat.le_of_lt (s.blk b hb).2.1)).2 ⟨h3, h4⟩
  rcases h with ⟨h3, h4⟩ | ⟨i, hi, h3, h4⟩
  · exact .inl ⟨h3, by have : q.toNat < (frm m0).toNat := h4; omega⟩
  · rcases i with _ | _ | _ | _ | i
    · have h3 : (frm m0).toNat + 0 ≤ q.toNat := h3
      have h4 : q.toNat < (frm m0).toNat + 10752 := h4
      exact .inl ⟨by omega, h4⟩
    · exact .inr ⟨(p1, plBytes), by simp, hb _ (by simp) h3 h4⟩
    · exact .inr ⟨(p2, rowsBytes), by simp, hb _ (by simp) h3 h4⟩
    · exact .inr ⟨(p3, sumsBytes), by simp, hb _ (by simp) h3 h4⟩
    · omega

/-- What the claim reads is off the body's places. -/
theorem Cl.nloc (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) {q : BitVec 64} (h1 : ¬ scratchRet m0 S q) (h2 : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ¬ InRange b.1 b.2 q) :
    ¬ (layOf m0 p1 p2 p3).Loc S' q := fun h ↦ (c.loc s h).elim (fun h ↦ h1 (c.lo_stk h)) fun ⟨b, hb, h⟩ ↦ h2 b hb h

/-- A range of the job's or of the runtime's GOT. -/
theorem Cl.rg (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) {x : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap x n) (hm : ∀ i < n, (d.get? (x + BitVec.ofNat 64 i)).isSome)
    (hr : ∀ i < n, R (x + BitVec.ofNat 64 i) ∨ HeapGot (x + BitVec.ofNat 64 i)) : Rg (layOf m0 p1 p2 p3) S' 𝒞 d x n :=
  ⟨hn, hw, fun i hi ↦ ⟨(hr i hi).elim .inl fun h ↦ .inr (.inr (.inr (.inl h))), c.nloc s (c.off _ ((hr i hi).imp_right .inr)) fun b hb h ↦ ((s.blk b hb).2.2 _ h).2.2.2.1 (hr i hi), hm i hi⟩⟩

theorem Cl.rgJ (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) (j : Jin rt S S' E M R e d) {x : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap x n) (hr : ∀ i < n, PartRd E M (x + BitVec.ofNat 64 i)) :
    Rg (layOf m0 p1 p2 p3) S' 𝒞 d x n :=
  c.rg s hn hw (fun i hi ↦ by rw [j.eq _ (hr i hi)]; exact j.inp.mapped _ (hr i hi)) fun i hi ↦ .inl (j.sub _ (hr i hi))

theorem Cl.rgS (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) : Rg (layOf m0 p1 p2 p3) S' 𝒞 d sl 72 :=
  ⟨by decide, s.nw, fun i hi ↦ by
    have hi' : InRange sl 72 (sl + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
    exact ⟨(s.rd _ hi').1, c.nloc s (s.rd _ hi').2 fun b hb h ↦ ((s.blk b hb).2.2 _ h).2.2.2.2 hi', s.map i hi⟩⟩

omit [Host] in
/-- **A number of the job's**, as memory `d` holds it. -/
theorem Jin.num [Kraken.Labels] (j : Jin rt S S' E M R e d) {x : BitVec 64} {n v : Nat} (hw : WordAt e x n v) (hr : ∀ i < n, PartRd E M (x + BitVec.ofNat 64 i)) : wordOf d x n = v :=
  (wordOf_congr fun i hi ↦ j.eq _ (hr i hi)).trans hw.2

omit [Host] in
/-- **A word of the job's.** -/
theorem Jin.word [Kraken.Labels] (j : Jin rt S S' E M R e d) {x y : BitVec 64} {n o v : Nat} (ho : x = y + BitVec.ofNat 64 o) (hon : o + 8 ≤ n) (hn : n ≤ 2 ^ 64) (hr : ∀ q, InRange y n q → PartRd E M q)
    (hw : WordAt e x 8 v) : wordAt d x = BitVec.ofNat 64 v := by
  unfold wordAt
  rw [j.num hw fun i hi ↦ ?_]
  rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hr _ (inRange_ofNat (by omega) hn)

omit [Host] in
theorem low_le {F r : Nat} (h1 : S' + 8 ≤ F) (h2 : F + 10808 ≤ r) (h3 : r + 8 ≤ 2 ^ 64) : F - 8 - S' + (8 + S' + 10752) ≤ 2 ^ 64 := by
  obtain ⟨t, rfl⟩ : ∃ t, F = S' + 8 + t := ⟨F - (S' + 8), by omega⟩
  rw [show S' + 8 + t - 8 - S' = t by omega, ← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.le_trans (Nat.le_trans (Nat.add_le_add (show t + 8 + S' ≤ S' + 8 + t by omega) (show 10752 ≤ 10808 by decide)) h2) (Nat.le_trans (Nat.le_add_right _ 8) h3)

/-- **The places.** -/
theorem Cl.geoL (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) : Geo (layOf m0 p1 p2 p3) S' 𝒞 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have b1 := s.blk (p1, plBytes) (by simp)
  have b2 := s.blk (p2, rowsBytes) (by simp)
  have b3 := s.blk (p3, sumsBytes) (by simp)
  have hp := s.pw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hp
  obtain ⟨⟨h12, h13⟩, h23⟩ := hp
  -- two ranges without a common byte
  have sep : ∀ {x y : BitVec 64} {n m : Nat}, 0 < n → 0 < m → x.toNat + n ≤ 2 ^ 64 → y.toNat + m ≤ 2 ^ 64 → (∀ q, InRange x n q → ¬ InRange y m q) → x.toNat + n ≤ y.toNat ∨ y.toNat + m ≤ x.toNat := by
    intro x y n m hn hm hx hy h
    by_contra hc
    rcases Nat.le_total x.toNat y.toNat with h' | h'
    · exact h y ((Sym.inRange_iff hx).2 (by omega)) ((Sym.inRange_iff hy).2 (by omega))
    · exact h x ((Sym.inRange_iff hx).2 (by omega)) ((Sym.inRange_iff hy).2 (by omega))
  have lo : ∀ {y : BitVec 64} {m : Nat}, 0 < m → y.toNat + m < 2 ^ 64 → (∀ q, InRange y m q → ¬ scratchRet m0 S q) → y.toNat + m ≤ (frm m0).toNat - 8 - S' ∨ (frm m0).toNat + frB ≤ y.toNat := by
    intro y m hm hy h
    have e1 : (frm m0 - BitVec.ofNat 64 (8 + S')).toNat = (frm m0).toNat - 8 - S' := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hle : (frm m0 - BitVec.ofNat 64 (8 + S')).toNat + (8 + S' + 10752) ≤ 2 ^ 64 := by rw [e1]; exact low_le g2 g3 g5
    have := sep (x := frm m0 - BitVec.ofNat 64 (8 + S')) (n := 8 + S' + 10752) (by omega) hm hle (Nat.le_of_lt hy) fun q hq hq' ↦ by
      rw [Sym.inRange_iff hle, e1] at hq
      exact h q hq' (c.lo_stk ⟨hq.1, by omega⟩)
    rw [e1] at this
    show _ ∨ (frm m0).toNat + 10752 ≤ _
    omega
  have l1 := lo (y := p1) (m := plBytes) (by decide) b1.2.1 fun q hq ↦ (b1.2.2 q hq).2.2.1
  have l2 := lo (y := p2) (m := rowsBytes) (by decide) b2.2.1 fun q hq ↦ (b2.2.2 q hq).2.2.1
  have l3 := lo (y := p3) (m := sumsBytes) (by decide) b3.2.1 fun q hq ↦ (b3.2.2 q hq).2.2.1
  have s12 := sep (show 0 < plBytes by decide) (show 0 < rowsBytes by decide) (Nat.le_of_lt b1.2.1) (Nat.le_of_lt b2.2.1) h12
  have s13 := sep (show 0 < plBytes by decide) (show 0 < sumsBytes by decide) (Nat.le_of_lt b1.2.1) (Nat.le_of_lt b3.2.1) h13
  have s23 := sep (show 0 < rowsBytes by decide) (show 0 < sumsBytes by decide) (Nat.le_of_lt b2.2.1) (Nat.le_of_lt b3.2.1) h23
  refine ⟨g1, by show S' + 8 ≤ (frm m0).toNat; omega, fun i hi ↦ ?_, ?_, fun i h0 hi ↦ ?_, fun i hi j hj hne ↦ ?_, s.al, fun q hq ↦ ?_⟩
  · rcases i with _ | _ | _ | _ | i
    · show (frm m0).toNat + 10752 ≤ _; omega
    · exact Nat.le_of_lt b1.2.1
    · exact Nat.le_of_lt b2.2.1
    · exact Nat.le_of_lt b3.2.1
    · omega
  · show (frm m0).toNat + 10752 + 64 ≤ _; omega
  · rcases i with _ | _ | _ | _ | i
    · omega
    · exact l1
    · exact l2
    · exact l3
    · omega
  · have f1 : ∀ {y m : Nat}, y + m ≤ (frm m0).toNat - 8 - S' ∨ (frm m0).toNat + frB ≤ y → (frm m0).toNat + frB ≤ y ∨ y + m ≤ (frm m0).toNat := fun h ↦ by omega
    have f2 : ∀ {y m : Nat}, y + m ≤ (frm m0).toNat - 8 - S' ∨ (frm m0).toNat + frB ≤ y → y + m ≤ (frm m0).toNat ∨ (frm m0).toNat + frB ≤ y := fun h ↦ by omega
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | exact f1 l1 | exact f1 l2 | exact f1 l3 | exact f2 l1 | exact f2 l2 | exact f2 l3 | exact s12 | exact s13 | exact s23 | exact s12.symm | exact s13.symm | exact s23.symm
  · rcases c.loc s hq with h | ⟨b, hb, h⟩
    · have := c.lo_stk h
      exact ⟨.inr (.inr (.inl this)), .inr (.inl this)⟩
    · have := (s.blk b hb).2.2 q h
      exact ⟨this.1, this.2.1⟩

omit [Host] in
theorem lcpi_len : ∀ n ∈ lcpiNs, 0 < (lcpiBytes n).length := by decide

/-- **The body's premise.** -/
theorem Cl.bodyB (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) (j : Jin rt S S' E M R e d) (hp : Placed code k) (hg : ∀ q, HeapGot q → d.get? q = m0.dmem.get? q) :
    Body (layOf m0 p1 p2 p3) S' 𝒞 k d := by
  have hc : ∀ n ∈ lcpiNs, ∀ i < (lcpiBytes n).length, PartRd E M (addrOf (lcpi n) + BitVec.ofNat 64 i) := fun n hn i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, hn, inRange_ofNat hi (by have := (j.inp.consts n hn).2.1; unfold NoWrap at this; omega)⟩))))))))))))
  refine ⟨c.geoL s, ⟨fun n hn ↦ ⟨fun i hi ↦ (j.eq _ (hc n hn i hi)).trans ((j.inp.consts n hn).1 i hi), (j.inp.consts n hn).2⟩, fun n hn ↦ c.rgJ s j (lcpi_len n hn) (j.inp.consts n hn).2.1 (hc n hn)⟩, hp,
    ProverAsm.Runtime.X64.memsetR_claim c.budget, ProverAsm.Runtime.X64.memcpyR_claim c.budget, fun f hf ↦ ?_⟩
  have hf' : f ∈ runtimeSyms ∧ f ≠ "__tls_get_addr" := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  obtain ⟨h1, h2⟩ := c.got f hf'.1
  have hh : ∀ i < 8, HeapGot (gotAddr f + BitVec.ofNat 64 i) := fun i hi ↦ ⟨f, hf'.1, hf'.2, inRange_ofNat hi (by decide)⟩
  have h3 := h1.of_agree (d' := d) fun i hi ↦ hg _ (hh i hi)
  exact ⟨c.rg s (by decide) h2 h3.1 fun i hi ↦ .inr (hh i hi), h3⟩

/-- **What the body reads of the job and of its slot.** -/
theorem Cl.jb (c : Cl rt S S' R W m0) (s : Slt S R W m0 bs sl p1 p2 p3 d) (j : Jin rt S S' E M R e d) : Jb (layOf m0 p1 p2 p3) S' 𝒞 d E M sl := by
  have i := j.inp
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := i.noWrap
  have self : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the job's ranges
  have q4 : ∀ q, InRange E.fold 24 q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inl h)))
  have q5 : ∀ q, InRange E.layer 32 q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inl h))))
  have q6 : ∀ q, InRange E.groups 48 q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have q7 : ∀ q, InRange E.weightsV 24 q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have q8 : ∀ q, InRange E.rounds (8 * M.rounds.length) q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  have q9 : ∀ q, InRange E.order (3200 * 24) q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  have q10 : ∀ q, InRange E.starts (514 * 24) q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  have q11 : ∀ q, InRange E.weights (24 * M.nW) q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have q14 : ∀ q, WitLayer.WitFp E.wit M.V q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))))
  have rj : ∀ {x : BitVec 64} {n : Nat}, 0 < n → n ≤ 2 ^ 64 → NoWrap x n → (∀ q, InRange x n q → PartRd E M q) → Rg (layOf m0 p1 p2 p3) S' 𝒞 d x n := fun h1 h2 h3 h4 ↦
    c.rgJ s j h1 h3 fun i hi ↦ h4 _ (inRange_ofNat hi h2)
  have sw := s.wd
  have slw : ∀ o : Nat, o < 9 → wordAt d (sl + BitVec.ofNat 64 (8 * o)) = slW p1 p2 p3 o := fun o ho ↦ sw o ho
  have hlen : ∀ q < M.rounds.length, 8 * q + 8 ≤ 8 * M.rounds.length := fun q hq ↦ by omega
  have hnn : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → n ≤ 2 ^ 64 := fun h ↦ by unfold NoWrap at h; omega
  have z0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  have sub : ∀ {x : BitVec 64} {n o m : Nat}, 0 < m → Rg (layOf m0 p1 p2 p3) S' 𝒞 d x n → o + m ≤ n → Rg (layOf m0 p1 p2 p3) S' 𝒞 d (x + BitVec.ofNat 64 o) m := fun hm h ho ↦ h.sub hm ho
  have inb : ∀ {x : BitVec 64} {n o m : Nat} {P : BitVec 64 → Prop}, (∀ q, InRange x n q → P q) → o + m ≤ n → n ≤ 2 ^ 64 → ∀ i < m, P (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h1 h2 h3 i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h1 _ (inRange_ofNat (by omega) h3)
  have gP := (j.word (y := E.fold) (n := 24) (o := 8) rfl (by decide) (by decide) q4 i.fold.2.1).trans (self _)
  have oP := (j.word (y := E.groups) (n := 48) (o := 8) rfl (by decide) (by decide) q6 i.groups.1).trans (self _)
  have sP := (j.word (y := E.groups) (n := 48) (o := 32) rfl (by decide) (by decide) q6 i.groups.2.2.1).trans (self _)
  exact {
    grp := ⟨rj (by decide) (by decide) n9 q9, rj (by decide) (by decide) n10 q10, fun dg hd p hp ↦ j.num (i.order dg hd p hp) (inb q9 (by omega) (by decide)),
      fun dg hd v hv ↦ j.num (i.starts dg hd v hv) (inb q10 (by omega) (by decide)), i.digits⟩
    ptr := ⟨c.rgS s, rj (by decide) (by decide) n4 q4, rj (by decide) (by decide) n6 q6, slw 4 (by decide), slw 5 (by decide), gP, oP,
      j.word (y := E.groups) (n := 48) (o := 16) rfl (by decide) (by decide) q6 i.groups.2.1, sP, j.word (y := E.groups) (n := 48) (o := 40) rfl (by decide) (by decide) q6 i.groups.2.2.2⟩
    wgt := fun t ht ↦ by
      have hW : t < M.nW := Nat.lt_of_lt_of_le ht i.enough
      have h24 : 24 * t + 24 ≤ 24 * M.nW := by omega
      refine ⟨rj (by decide) (by decide) n4 q4, rj (by decide) (by decide) n7 q7, sub (by decide) (rj (by omega) (hnn n11) n11 q11) h24, 
        (j.word (y := E.fold) (n := 24) (o := 16) rfl (by decide) (by decide) q4 i.fold.2.2).trans (self _), (j.word (y := E.weightsV) (n := 24) (o := 8) rfl (by decide) (by decide) q7 i.weightsV.1).trans (self _),
        j.word (y := E.weightsV) (n := 24) (o := 16) rfl (by decide) (by decide) q7 i.weightsV.2, hW, by have := hnn n11; omega, fun u hu ↦ ?_⟩
      have hw := i.weights t hW
      have key : ∀ o, o + 8 ≤ 24 → ∀ v, KeccakF.WordAt e (E.weights + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) v → wordAt d (E.weights + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) = v := fun o ho v hv ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hv ⊢
        exact (j.word (y := E.weights) (o := 24 * t + o) rfl (by omega) (hnn n11) q11 (LibcWitness.wordAt_of_byteOf hv)).trans (self _)
      rcases u with _ | _ | _ | u
      · exact key 0 (by decide) _ (by rw [BitVec.add_zero]; exact hw.1)
      · exact key 8 (by decide) _ hw.2.1
      · exact key 16 (by decide) _ hw.2.2
      · omega
    slP := slw 1 (by decide)
    slL := slw 2 (by decide)
    slS := slw 7 (by decide)
    slN := slw 8 (by decide)
    lyP := (j.word (y := E.fold) (n := 24) (o := 0) rfl (by decide) (by decide) q4 (by rw [BitVec.add_zero]; exact i.fold.1)).trans (self _)
    rLy := rj (by decide) (by decide) n5 q5
    roP := (j.word (y := E.layer) (n := 32) (o := 8) rfl (by decide) (by decide) q5 i.layer.1).trans (self _)
    roL := j.word (y := E.layer) (n := 32) (o := 16) rfl (by decide) (by decide) q5 i.layer.2.1
    wiP := (j.word (y := E.layer) (n := 32) (o := 24) rfl (by decide) (by decide) q5 i.layer.2.2).trans (self _)
    rWi := rj (by decide) (by decide) i.witAt.1.2.1 fun q h ↦ q14 q (.inl h)
    wrt := j.word (y := E.wit) (n := 88) (o := 80) rfl (by decide) (by decide) (fun q h ↦ q14 q (.inl h)) i.wit.1
    lg := ⟨j.num i.wit.2.1 (inb (x := E.wit) (n := 88) (fun q h ↦ q14 q (.inl h)) (by decide) (by decide)), i.wit.2.2⟩
    rRo := fun q hq ↦ ⟨sub (by decide) (rj (by omega) (hnn n8) n8 q8) (hlen q hq), j.word (y := E.rounds) rfl (hlen q hq) (hnn n8) q8 (i.rounds q hq), by have := (i.rounds q hq).2; have h := wordOf_lt_pow e (E.rounds + BitVec.ofNat 64 (8 * q)) 8; omega⟩
    wit := WitLayer.witFrame _ _ _ _ i.witAt.1 fun q hq ↦ j.eq q (q14 q hq)
    witFp := fun q hq ↦ ⟨.inl (j.sub q (q14 q hq)), c.nloc s (c.off q (.inl (j.sub q (q14 q hq)))) fun b hb h ↦ ((s.blk b hb).2.2 _ h).2.2.2.1 (.inl (j.sub q (q14 q hq))),
      by rw [j.eq q (q14 q hq)]; exact i.mapped q (q14 q hq)⟩
    blk := i.blocks
    fit := i.fit }

theorem ptrP {env : Env} {r : Nat} {o : Nat} {x : BitVec 64} (h : env.base r = x) : (Sym.ptr r (o : Int)).eval env = x + BitVec.ofNat 64 o := by
  show env.base r + BitVec.ofInt 64 (o : Int) = _
  rw [h, BitVec.ofInt_natCast]

/-- **The loop's constants** (`75 → 84`): the claim at its first task. -/
theorem msk_step {L : Lay} {C : Conf} (B : Body L S' C k d) {a b : Nat} {acc : ℕ → F192Unreduced} {rb : BitVec 64} {st : MachineState} (h0 : At L S' k d 75 st)
    (rbx : reg st.data .rbx = sl) (r13 : reg st.data .r13 = E.fold) (r12 : reg st.data .r12 = BitVec.ofNat 64 b) (r14 : reg st.data .r14 = BitVec.ofNat 64 a) (rbp : reg st.data .rbp = rb)
    (sm : SumsAt L acc st.data.dmem) {P : MachineState → Prop} (cont : ∀ st1, TskI L S' k d E.fold sl rb (BitVec.ofNat 64 b) acc a st1 → Eventually C.tr P st1) : Eventually C.tr P st := by
  have hT : Tp.Ok mkT L S' C d [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine mkT.go (rs := []) B.geo B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) (n := 0) uMk (fun lf hlf ↦ ?_)
    h0.pc fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    trivial
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := mk_regs
  have kr := hL.kr g1
  have hc : Chg L S' (frl [(8, 24), (296, 304), (7584, 7648)]) st.data.dmem s1.data.dmem := hL.chg g3 fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, 0, 7648, rfl, (0, 8, 24), by decide, rfl, by decide, by decide⟩
    · exact ⟨0, 0, 7648, rfl, (0, 296, 304), by decide, rfl, by decide, by decide⟩
    · exact ⟨0, 0, 7648, rfl, (0, 7584, 7648), by decide, rfl, by decide, by decide⟩
  refine cont s1 ⟨hL.at' rfl g1 h0.df h0.live hc (fun p hp ↦ by revert p; decide), hL.reg g2, (kr .r13 (by decide) rfl).trans r13, (kr .rbx (by decide) rfl).trans rbx, (kr .r14 (by decide) rfl).trans r14,
    (kr .r12 (by decide) rfl).trans r12, (kr .rbp (by decide) rfl).trans rbp, fun p hp ↦ ?_, sm.keep B.geo hc (by decide)⟩
  have hw : ∀ o, o + 8 ≤ 7648 → L.w s1.data.dmem 0 o = (loadSym uMk.S0.mem 0 o 8).eval (mkT.env L [] st.data 0) := fun o ho ↦ by
    have := hL.fr (u := o) ho
    exact this
  simp only [tskW, List.mem_cons, masks, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩
  · exact (hw 8 (by decide)).trans (by rw [g4]; exact r13)
  · exact (hw 16 (by decide)).trans (by rw [g5]; exact rbx)
  · exact (hw 296 (by decide)).trans (by rw [g6]; exact r12)
  · exact (hw (7584 + 8 * j) (by omega)).trans (by rw [(g7 j hj).1]; rfl)
  · exact (hw (7616 + 8 * j) (by omega)).trans (by rw [(g7 j hj).2]; rfl)

/-- **The return** (`1869 →`). -/
theorem Cl.ret (c : Cl rt S S' R W m0) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1869)) (hdf : st.data.df = false) (rbp : reg st.data .rbp = rspOf m0 - 8#64)
    (pm : Pm S R (fun _ ↦ False) m0 st.data.dmem) {P : MachineState → Prop} (cont : ∀ st1, st1.pc = retOf m0 → rspOf st1.data = rspOf m0 + 8#64 →
      (∀ g, calleeSaved g = true → reg st1.data g = reg m0 g) → st1.data.df = false → (∀ q, st1.data.dmem.get? q = st.data.dmem.get? q) → Kept st.data.dmem st1.data.dmem → Eventually (𝒞).tr P st1) :
    Eventually (𝒞).tr P st := by
  obtain ⟨-, -, g3, g4, g5, g6, -⟩ := c.geo
  have hr : ∀ i r, [(rspOf m0 - 48#64, 56)][i]? = some r → RgOk S R W m0 bs st.data.dmem [(rspOf m0 - 48#64, 56)] [0] i r := fun i r hi ↦ by
    rcases i with _ | i
    · cases hi
      refine ⟨fun i hi ↦ pm.stk _ (c.push_stk hi), ?_, fun i hi ↦ .inr (.inr (.inl (c.push_stk hi))), .inl (by simp)⟩
      have e1 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by rw [BitVec.toNat_sub]; show (2 ^ 64 - 48 + _) % _ = _; omega
      show (rspOf m0 - 48#64).toNat + 56 ≤ _
      omega
    · cases hi
  have b0 : (gE st.data [(rspOf m0 - 48#64, 56)] [0] 0).base 0 = rspOf m0 - 48#64 := gE_base (n := 56) rfl
  have ld : ∀ o, (Sym.load 0 o 8).eval (gE st.data [(rspOf m0 - 48#64, 56)] [0] 0) = wordAt st.data.dmem (rspOf m0 - 48#64 + BitVec.ofNat 64 o) := fun o ↦ gE_ld (n := 56) rfl
  refine Cl.run hp hr (ret := 0) uRt hpc ?_ (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; trivial) fun hwf lf hlf st1 hm _ hok hd ↦ ?_
  · refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    refine rbp.trans ((ptrP (o := 40) b0).trans ?_).symm
    bv_omega
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3'⟩ := rt_regs
  refine cont st1 ?_ ?_ (fun g hg ↦ ?_) (hd.trans hdf) (fun q ↦ ?_) (hm.kept_ro hwf)
  · refine (show st1.pc = Int64.ofBitVec _ from hok).trans ?_
    rw [ld 48, show rspOf m0 - 48#64 + BitVec.ofNat 64 48 = rspOf m0 from BitVec.sub_add_cancel _ _, wordAt_congr' pm.ret, ← word_eq fun i hi ↦ c.stk0 (by
      have := c.push_stk (i := 48 + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show rspOf m0 - 48#64 + BitVec.ofNat 64 48 = rspOf m0 from BitVec.sub_add_cancel _ _] at this)]
    rfl
  · refine (hm.regs _ _ g2).trans ((ptrP (o := 56) b0).trans ?_)
    bv_omega
  · have key : ∀ p ∈ savedW, reg st1.data p.2 = reg m0 p.2 := fun p hp ↦ (hm.regs _ _ (g3' p hp)).trans ((ld _).trans (wordAt_of (pm.top p hp)))
    have : ∃ p ∈ savedW, p.2 = g := by revert hg; cases g <;> decide
    obtain ⟨p, hp, rfl⟩ := this
    exact key p hp
  · exact hm.sameOutside_within (lim := []) hwf (by rw [writesWithin, g1]; rfl) q fun ⟨_, h, _⟩ ↦ (nomatch h)

/-- **The claim's body** (`75 →` the return): the tasks `[a, b)` on the slot's sums. -/
theorem Cl.body (c : Cl rt S S' R W m0) (hp : Placed code k) {kL : Nat} (hpL : Placed WitnessLayer.code kL) (h16 : 16 ≤ S') {st : MachineState} (h : Bd S k R (fun _ ↦ False) m0 75 st)
    (s : Slt S R W m0 bs sl p1 p2 p3 st.data.dmem) (j : Jin rt S S' E M R e st.data.dmem) {a b : Nat} (hab : a < b ∧ b ≤ M.tasks) (rsi : reg m0 .rsi = BitVec.ofNat 64 a)
    (rdx : reg m0 .rdx = BitVec.ofNat 64 b) (rbx : reg st.data .rbx = sl) (r13 : reg st.data .r13 = E.fold) {acc : ℕ → F192Unreduced} (sm : SumsAt (layOf m0 p1 p2 p3) acc st.data.dmem)
    {P : MachineState → Prop} (cont : ∀ st1, st1.pc = retOf m0 → rspOf st1.data = rspOf m0 + 8#64 → (∀ g, calleeSaved g = true → reg st1.data g = reg m0 g) → st1.data.df = false →
      SumsAt (layOf m0 p1 p2 p3) ((List.range' a (b - a)).foldl (partTask M) acc) st1.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → (∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ¬ InRange b.1 b.2 q) → st1.data.dmem.get? q = st.data.dmem.get? q) → Kept st.data.dmem st1.data.dmem →
      Eventually (𝒞).tr P st1) : Eventually (𝒞).tr P st := by
  obtain ⟨-, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have B := c.bodyB s j hp fun q hq ↦ h.pm.fix q (.inr (.inr hq))
  have J := c.jb s j
  have hmap : ∀ q, (layOf m0 p1 p2 p3).Loc S' q → (st.data.dmem.get? q).isSome := fun q hq ↦ by
    rcases c.loc s hq with h' | ⟨b, hb, h'⟩
    · exact h.pm.stk q (c.lo_stk h')
    · obtain ⟨m, hlt, -⟩ := s.blk b hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((Sym.inRange_iff (Nat.le_of_lt hlt)).1 h').1 ((Sym.inRange_iff (Nat.le_of_lt hlt)).1 h').2
      exact m i hi
  refine msk_step B (rb := rspOf m0 - 8#64) ⟨h.pc, h.rsp, h.df, hmap, fun _ _ ↦ rfl⟩ rbx r13 (h.r12.trans rdx) (h.r14.trans rsi) h.rbp sm fun s1 h1 ↦ ?_
  refine task_loop B J hpL h16 hab.2 (b - a - 1) a acc (by omega) s1 h1 fun s2 h2 bp2 sm2 ↦ ?_
  have hL := h2.live
  have same : ∀ q, ¬ scratchRet m0 S q → (∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ¬ InRange b.1 b.2 q) → s2.data.dmem.get? q = st.data.dmem.get? q := fun q h3 h4 ↦ hL.fix q (c.nloc s h3 h4)
  have kept : Kept st.data.dmem s2.data.dmem := fun q hq ↦ by
    by_cases hl : (layOf m0 p1 p2 p3).Loc S' q
    · exact hL.map q hl
    · rw [hL.fix q hl]; exact hq
  have offB : ∀ {q}, R q ∨ False ∨ HeapGot q → ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ¬ InRange b.1 b.2 q := fun hq b hb h' ↦
    ((s.blk b hb).2.2 _ h').2.2.2.1 (hq.imp_right fun h ↦ h.resolve_left id)
  have top : ∀ i < 56, s2.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) = st.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ hL.fix _ fun hl ↦ by
    have hs := c.push_stk hi
    have e1 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by rw [BitVec.toNat_sub]; show (2 ^ 64 - 48 + _) % _ = _; omega
    have e2 : (rspOf m0 - 48#64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := by rw [Sym.toNat_add_ofNat _ _ (by omega), e1]
    rcases c.loc s hl with h' | ⟨b, hb, h'⟩
    · have := h'.2; omega
    · exact ((s.blk b hb).2.2 _ h').2.2.1 hs
  have pm2 : Pm S R (fun _ ↦ False) m0 s2.data.dmem := by
    refine ⟨fun q hq ↦ kept q (h.pm.stk q hq), fun q hq ↦ (same q (c.off q (hq.imp_right fun h ↦ .inr (h.resolve_left id))) (offB hq)).trans (h.pm.fix q hq), fun p hp ↦ (h.pm.top p hp).of_agree fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hp8 : p.1 + 8 ≤ 48 := by revert p; decide
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact top _ (by omega)
    · have := top (48 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show rspOf m0 - 48#64 + BitVec.ofNat 64 48 = rspOf m0 from BitVec.sub_add_cancel _ _] at this
      exact this.trans (h.pm.ret i hi)
  rw [show b - a - 1 + 1 = b - a by omega] at sm2
  refine c.ret hp h2.pc h2.df bp2 pm2 fun s3 p3' r3 k3 d3 m3 kp3 ↦ cont s3 p3' r3 k3 d3 (fun n hn i hi ↦ ?_) (fun q h3 h4 ↦ (m3 q).trans (same q h3 h4)) fun q hq ↦ kp3 q (kept q hq)
  rw [← sm2 n hn i hi]
  unfold Lay.w
  exact wordAt_congr' fun _ _ ↦ m3 _

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
