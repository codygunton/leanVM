module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.XMap
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.MemCall
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NewRootC

/-!
# A level of the climb: the checks read

- `CallLeaf`, `AtLeaf`: a call leaf's and a cut leaf's facts, from `callLeaf` and `atLeaf`.
- `wordsAt_get`, `onlyIn_get`: the bytes a leaf's writes give, or keep.
- `at_clk`: the climb's cut knowing `pi` and `n` (`Clk`), from `Cl` and the bytes there.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-! ## The leaves' facts -/

/-- **A call leaf's facts** (`callLeaf`). -/
structure CallLeaf (A B : Cut2) (l : Label) (σ : List (Nat × Sym)) (p : Nat)
    (lim : List (Nat × Nat × Nat)) (q od q' os len : Nat) (lf : Leaf) : Prop where
  stop : lf.stop = .call l B.i
  ret : A.ret = B.i
  rsp : lf.S.reg .rsp = some (.ptr 0 0)
  rdi : lf.S.reg .rdi = some (.ptr q od)
  rsi : lf.S.reg .rsi = some (.ptr q' os)
  rdx : lf.S.reg .rdx = some (.lit len)
  ww : writesWithin lf.S lim = true
  ok : callOk2 σ [] [] A B p lf.S lim [(q, od, od + len)] [] = true
  cov : (A.dirty ++ [(0, 0, fsz)]).all (covered σ [] A B) = true
  len : B.rs.length ≤ p
  al : B.aliases = []
  bd : B.bounds = []

theorem callLeaf_sound {A B : Cut2} {l : Label} {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} {q od q' os len : Nat} {lf : Leaf}
    (h : callLeaf A B l σ p lim q od q' os len lf = true) :
    CallLeaf A B l σ p lim q od q' os len lf := by
  simp only [callLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **A cut leaf's facts** (`atLeaf`). -/
structure AtLeaf (A B : Cut2) (σ : List (Nat × Sym)) (p : Nat) (lim : List (Nat × Nat × Nat))
    (lf : Leaf) : Prop where
  stop : lf.stop = .at B.i
  ok : edgeOk2 σ A B p lf.S lim = true
  cov : covH σ A B lim = true

theorem atLeaf_sound {A B : Cut2} {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    {lf : Leaf} (h : atLeaf A B σ p lim lf = true) : AtLeaf A B σ p lim lf := by
  simp only [atLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, edgeOk2_of_edgeOkF h.1.2, h.2⟩

theorem writesWithin_of_edgeOk2 {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem wordsAt_spec {S : SState} {r o : Nat} {v : Sym} {n : Nat} (h : wordsAt S r o v n = true) :
    ∀ t < n, findWrite r (o + t) S.mem = some (v, t) := by
  intro t ht
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa using this

/-- A byte no write covers. -/
theorem findWrite_miss {r t : Nat} {ws : List Write}
    (h : ∀ w ∈ ws, ¬(w.r = r ∧ w.off ≤ t ∧ t < w.off + w.n)) : findWrite r t ws = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [findWrite_cons, ite_eq_right_of_eq_false _ _ (eq_false (h w List.mem_cons_self))]
    exact ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')

theorem onlyIn_spec {S : SState} {r sz : Nat} {ok : List (Nat × Nat)} (h : onlyIn S r sz ok = true) :
    ∀ t < sz, (∃ q ∈ ok, q.1 ≤ t ∧ t < q.2) ∨ findWrite r t S.mem = none := by
  intro t ht
  simp only [onlyIn, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.mem_range,
    decide_eq_true_eq, List.any_eq_true] at h
  by_cases hq : ∃ q ∈ ok, q.1 ≤ t ∧ t < q.2
  · exact .inl hq
  refine .inr (findWrite_miss fun w hw ⟨hr, h1, h2⟩ => ?_)
  rcases h w hw with hb | hb
  · rw [show Nat.beq w.r r = true by simpa using hr] at hb
    cases hb
  · have := hb (t - w.off) (by omega)
    rw [show w.off + (t - w.off) = t by omega] at this
    exact this.elim (fun h => by omega) hq

/-! ## Bytes at a leaf -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- A byte the leaf did not write: the cut's. -/
theorem byte_kept (hm : Match env S m) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) {t : Nat} (ht : t < n) (h : findWrite r t S.mem = none) :
    m.dmem.get? (b + BitVec.ofNat 64 t) = env.mem0.get? (b + BitVec.ofNat 64 t) := by
  rw [hm.mem r b n hb t ht]
  unfold memByte
  rw [h]

/-- A `usize` the leaf wrote. -/
theorem usize_wrote (hm : Match env S m) {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (ho : o + 8 ≤ n) (hw : wordsAt S r o v 8 = true) :
    UsizeAt m.dmem (off b o) (v.eval env).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb ho (wordsAt_spec hw))

/-- A 2-byte word of literal value the leaf wrote. -/
theorem word2_wrote (hm : Match env S m) {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hb : env.regions[r]? = some (b, n)) (ho : o + 2 ≤ n) (hv : v < 2 ^ 16)
    (hw : wordsAt S r o (.lit v) 2 = true) : WordAt m.dmem (off b o) 2 v := by
  have h2 : ∀ t < 2, m.dmem.get? (off b o + BitVec.ofNat 64 t) =
      some (byteOf (BitVec.ofNat 64 v) t) := by
    intro t ht
    simp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [wordsAt_spec hw t ht]
    rfl
  exact wordAt_of_digits (by omega) fun i hi => by
    rw [h2 i hi, ProverAsm.Bus.X64.byteOf_ofNat (by omega)]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
