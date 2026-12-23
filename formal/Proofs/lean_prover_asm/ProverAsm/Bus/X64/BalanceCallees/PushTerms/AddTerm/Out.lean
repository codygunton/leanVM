module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Search

/-!
# `leaf::add_term`: what the returns share

The returns build `AddTermPost`'s terms from the memory at the entry: the elements a return did not
write are the entry's (`elt_keep`), the `Vec`'s words too (`usize_keep`); a written element is a copy
(`copy48`) or the old source with a new coefficient (`TermAt.with_coef`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, low, ext]

/-- A byte of one range of a region. -/
theorem inLim_lohi [Kraken.Labels] {env : Env} {r lo hi : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {a : BitVec 64} (h : InLim env [(r, lo, hi)] a) :
    b.toNat + lo ≤ a.toNat ∧ a.toNat < b.toNat + hi := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  exact ⟨h1, h2⟩

/-- A byte of two ranges. -/
theorem inLim_pair [Kraken.Labels] {env : Env} {q1 q2 : Nat × Nat × Nat} {a : BitVec 64}
    (h : InLim env [q1, q2] a) : InLim env [q1] a ∨ InLim env [q2] a := by
  obtain ⟨q, hq, rest⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨_, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨_, List.mem_singleton_self _, rest⟩

/-- **A term with a new coefficient**: its source's 24 bytes kept, the coefficient's written. -/
theorem TermAt.with_coef {d d' : DataMem} {a : BitVec 64} {u : Term} {c : E} (h : TermAt d a u)
    (he : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hc : BytesAt d' (off a 24) c.toBytes) : TermAt d' a (u.1, c) := by
  have hu : ∀ o v, o + 8 ≤ 24 → UsizeAt d (Statement.Commit.off a o) v →
      UsizeAt d' (Statement.Commit.off a o) v := fun o v ho hv =>
    usize_move hv fun i hi => by
      simp only [Statement.Commit.off, addr_add]; exact he _ (by omega)
  rcases u with ⟨s, c0⟩
  obtain ⟨hs, -⟩ := h
  refine ⟨?_, hc⟩
  cases s with
  | col i => exact ⟨by simpa using hu 0 0 (by omega) (by simpa using hs.1), hu 8 _ (by omega) hs.2⟩
  | prod i i' =>
    exact ⟨by simpa using hu 0 1 (by omega) (by simpa using hs.1), hu 8 _ (by omega) hs.2.1,
      hu 16 _ (by omega) hs.2.2⟩
  | index => simpa using hu 0 2 (by omega) (by simpa using hs)

/-- **A copy of 48 bytes**: region `rd`'s, written with the words loaded from region `rs`. -/
theorem copy48 [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    (hwf : env.WFRo) {rs rd : Nat} {b bs : BitVec 64} {ns : Nat} (hb : env.regions[rd]? = some (b, 48))
    (hbs : env.regions[rs]? = some (bs, ns)) (hns : 48 ≤ ns)
    (hw : ∀ w < 6, ∀ t < 8, findWrite rd (8 * w + t) Sy.mem = some (.load rs (8 * w) 8, t)) :
    ∀ i < 48, m.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (bs + BitVec.ofNat 64 i) := by
  intro i hi
  rw [hm.mem rd b 48 hb i hi]
  unfold memByte
  obtain ⟨w, t, ht, rfl⟩ : ∃ w t, t < 8 ∧ i = 8 * w + t := ⟨i / 8, i % 8, by omega, by omega⟩
  rw [hw w (by omega) t ht]
  simp only [Sym.eval]
  rw [byteOf_load ht le_rfl, Env.base_eq hbs]
  have := hwf.mapped rs bs ns hbs (8 * w + t) (by omega)
  cases h : env.mem0.get? (bs + BitVec.ofNat 64 (8 * w + t)) with
  | none => rw [h] at this; cases this
  | some v => rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- An element's byte, as a number. -/
theorem elt_toNat (hpre : AddTermPre rt S σ0 ts t tp cap m0) {n : Nat} (hn : n < 48 * cap) :
    (tp + BitVec.ofNat 64 n).toNat = tp.toNat + n := by
  obtain ⟨-, -, -, -, hend⟩ := pre_buf hpre (by omega)
  exact toNat_add_ofNat _ _ (by omega)

/-- **An element the return did not write**: the entry's. -/
theorem elt_keep (hpre : AddTermPre rt S σ0 ts t tp cap m0) {d : DataMem} {R : BitVec 64 → Prop}
    (hd : SameOutside m0.dmem d R) {i : Nat} (hi : i < ts.size)
    (hR : ∀ b < 48, ¬R (tp + BitVec.ofNat 64 (48 * i + b))) : TermAt d (off tp (48 * i)) ts[i] :=
  TermAt.move (pre_elt hpre hi) fun b hb => by
    rw [off, addr_add]; exact hd _ (hR b hb)

omit [Kraken.Labels] in
/-- **A `Vec` word the return did not write**: the entry's. -/
theorem usize_keep {d : DataMem} {R : BitVec 64 → Prop} (hd : SameOutside m0.dmem d R) {o v : Nat}
    (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) (hR : ∀ i < 8, ¬R (reg m0 .rdi + BitVec.ofNat 64 (o + i))) :
    UsizeAt d (off (reg m0 .rdi) o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
    rw [off, addr_add]; exact hd _ (hR i hi)

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The `Vec`'s bytes, as numbers, off the frame and the buffer. -/
theorem vec_toNat (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {i : Nat} (hi : i < 24) :
    (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i ∧
      ¬InRange (rspOf m0 - BitVec.ofNat 64 32) 40 (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      (∀ n < 48 * cap, (reg m0 .rdi).toNat + i ≠ tp.toNat + n) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨⟨⟨hnw, hap⟩, -, -⟩, -, ⟨⟨hnwB, -⟩, -, -⟩, -, apRB, -⟩ := pre_regions hpre
  unfold NoWrap at hnw hnwB
  unfold Apart at hap apRB
  rw [toNat_sub_ofNat hS0] at hap
  have ht : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨ht, ?_, fun n hn => by omega⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), ht]
  omega

/-- The runtime owns none of the `Vec`. -/
theorem vec_notOwned (hpre : AddTermPre rt S σ0 ts t tp cap m0) :
    Statement.TranscriptTier.NotOwned σ0 [(reg m0 .rdi, 24)] := by
  obtain ⟨⟨⟨hnw, -⟩, hno, -⟩, -⟩ := pre_regions hpre
  rintro p ⟨r, hr, hin⟩
  rw [List.mem_singleton] at hr
  subst hr
  obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnw).mp hin).1 ((inRange_iff hnw).mp hin).2
  exact hno i hi

omit [Host] in
/-- **The terms at a return**, from the `Vec`'s words and the elements. -/
theorem termsAt_of {d : DataMem} {ts' : Array Term} {tp' : BitVec 64}
    {cap' : Nat} (hc : UsizeAt d (reg m0 .rdi) cap') (hp : UsizeAt d (off (reg m0 .rdi) 8) tp'.toNat)
    (hl : UsizeAt d (off (reg m0 .rdi) 16) ts'.size) (hle : ts'.size ≤ cap') (h63 : cap' < 2 ^ 63)
    (h0 : tp' ≠ 0) (h8 : tp'.toNat % 8 = 0) (he : ∀ i (hi : i < ts'.size), TermAt d (off tp' (48 * i)) ts'[i]) :
    TermsAt d (reg m0 .rdi) tp' ts' :=
  ⟨⟨cap', hc, hp, hl, hle, h63, h0, h8⟩, he⟩

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
