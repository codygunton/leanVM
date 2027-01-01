module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03
public import ProverAsm.Model.Whir.StackOpen.ProjectSweep
public import ProverAsm.Model.Whir.StackOpen.LiftEq

/-!
# `Terms::lift`'s pattern weights: the job

`filled_vec(n_blocks * n_patterns, |gs| chunks_mut(gs, n_patterns.max(1), …))` in `Terms::lift` (`crates/prover/pcs/src/stack_open/basis.rs`): element
`h · P + p` of the buffer is `Σ_c a[c] · gamma_c(h)` over the claims `c` of pattern `p`.

- `liftPatternsJob`: the job as an instance of the family's contract (`Chunks.ChunkJob`). `LiftPatternsRun`: what is to prove.
- `LiftShape`: the facts on the shape of the terms that rule out the code's five panics. `SweepOk.liftShape`: they follow from what `initial_basis` builds.
- `liftPatterns_ok`, `liftPatterns_mapped`: what the family asks of the job's data.
- `patternWeights_sum`: a new element is the sum that the code computes.
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Model.Whir.StackOpen (Pattern SweepOk)

@[expose] public section

/-- The model's terms. -/
abbrev Tms := ProverAsm.Model.Whir.StackOpen.Terms

/-- Where the closure finds its data: `cl` holds `u`; at `u` the address `tp` of the `Terms`, then the address `ap` and the length of `a`; `gp` is `gamma`'s
buffer, `pp` the patterns', `cps i` that of pattern `i`'s claims. -/
structure LiftPatternsAt extends ChunkEnv where
  u : BitVec 64
  tp : BitVec 64
  ap : BitVec 64
  gp : BitVec 64
  pp : BitVec 64
  cps : Nat → BitVec 64

/-- The claims of pattern `i`. -/
def claims (T : Tms) (i : Nat) : List Nat := (T.patterns.getD i default).claims

/-- **The shape of the terms**, for a row `a` of `na` entries: a block has at most `2^63` of each claim's `gamma`; each pattern's claims have their entry of `a`
and their `n_blocks` entries of `gamma`. -/
structure LiftShape (T : Tms) (na : Nat) : Prop where
  low : T.lowVars ≤ T.laneVars
  lane : T.laneVars < 64
  claim : ∀ i < T.patterns.length, ∀ c ∈ claims T i, c < na ∧ (c + 1) * T.nBlocks ≤ T.gamma.size

/-- **The job**: `n_blocks · P` elements, `max P 1` in a chunk. A pattern is `120` bytes, its claims' pointer at `32` and their number at `40`; of the `Terms`
the code reads `gamma`'s pointer and length (`8`), the patterns' (`56`), `lane_vars` and `low_vars` (`120`). -/
def liftPatternsJob [Kraken.Labels] (A : LiftPatternsAt) (T : Tms) (a : List E) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := max T.patterns.length 1
  n := T.nBlocks * T.patterns.length
  Rd p := InRange A.cl 8 p ∨ InRange A.u 24 p ∨ InRange A.tp 136 p ∨ InRange A.gp (24 * T.gamma.size) p ∨ InRange A.ap (24 * a.length) p ∨
    (∃ i < T.patterns.length, InRange (A.pp + BitVec.ofNat 64 (120 * i + 32)) 16 p) ∨
    (∃ i < T.patterns.length, InRange (A.cps i) (8 * (claims T i).length) p) ∨ InRange (addrOf ".LCPI667_0") 16 p
  Src d := (WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.tp.toNat ∧ WordAt d (A.u + 8#64) 8 A.ap.toNat ∧ WordAt d (A.u + 16#64) 8 a.length ∧
      WordAt d (A.tp + 8#64) 8 A.gp.toNat ∧ WordAt d (A.tp + 16#64) 8 T.gamma.size ∧ WordAt d (A.tp + 56#64) 8 A.pp.toNat ∧
      WordAt d (A.tp + 64#64) 8 T.patterns.length ∧ WordAt d (A.tp + 120#64) 8 T.laneVars ∧ WordAt d (A.tp + 128#64) 8 T.lowVars ∧
      Mapped d A.tp 136 ∧
      EsAt d A.gp T.gamma.toList ∧ EsAt d A.ap a ∧ TabAt d ".LCPI667_0" shuffle) ∧
    (∀ i < T.patterns.length, WordAt d (A.pp + BitVec.ofNat 64 (120 * i + 32)) 8 (A.cps i).toNat ∧
      WordAt d (A.pp + BitVec.ofNat 64 (120 * i + 32) + 8#64) 8 (claims T i).length ∧ NoWrap (A.cps i) (8 * (claims T i).length) ∧
      ∀ q < (claims T i).length, WordAt d (A.cps i + BitVec.ofNat 64 (8 * q)) 8 ((claims T i).getD q 0)) ∧
    (NoWrap A.cl 8 ∧ NoWrap A.u 24 ∧ NoWrap A.tp 136 ∧ NoWrap A.pp (120 * T.patterns.length)) ∧ LiftShape T a.length
  new _ j i := ((T.patternWeights a.toArray).getD j 0).toBytes.getD i 0

/-- The trampoline. -/
def liftPatternsLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB3B_5Terms4lifts_00E0E0E0B3F_"

/-- **To prove: the trampoline meets the contract** on `104` bytes of stack (six pushes and `56`), and no claim stops. -/
def LiftPatternsRun [Host] : Prop :=
  ∀ k, Placed BasisTermsClosure03.code k → ∀ rt S T vt cell A Tm a Stp, 104 ≤ S →
    (liftPatternsJob A Tm a).ChunksRun rt S T vt cell (Kraken.label! liftPatternsLabel) Stp

/-- The sum over the first `q` claims of pattern `p`, in block `h`. -/
def accE (T : Tms) (a : List E) (h p q : Nat) : E := (((claims T p).take q).map fun c ↦ a.getD c 0 * T.gamma.toList.getD (c * T.nBlocks + h) 0).sum

end

public section

/-- The sweep's facts give the shape, where `gamma` has `n_blocks` entries for each claim and `a` at least one. -/
theorem SweepOk.liftShape {T : Tms} (h : SweepOk T) {na : Nat} (hl : T.lowVars ≤ T.laneVars) (h64 : T.laneVars < 64)
    (hg : T.gamma.size = T.ranges.length * T.nBlocks) (ha : T.ranges.length ≤ na) : LiftShape T na := by
  refine ⟨hl, h64, fun i hi c hc ↦ ?_⟩
  have hm : c ∈ T.patterns.flatMap Pattern.claims := List.mem_flatMap.mpr ⟨T.patterns[i], List.getElem_mem hi, by
    rwa [claims, List.getD_eq_getElem _ _ hi] at hc⟩
  have hc := List.mem_range.mp (h.perm.mem_iff.mp hm)
  exact ⟨by omega, by rw [hg]; exact Nat.mul_le_mul_right _ hc⟩

/-- A part of a range that does not wrap around does not either. -/
theorem noWrap_sub {b : BitVec 64} {N o n : Nat} (hN : NoWrap b N) (h : o + n ≤ N) : NoWrap (b + BitVec.ofNat 64 o) n := by
  unfold NoWrap at hN ⊢
  have := Nat.mod_le (b.toNat + o) (2 ^ 64)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  omega

theorem accE_zero (T : Tms) (a : List E) (h p : Nat) : accE T a h p 0 = 0 := rfl

theorem accE_succ (T : Tms) (a : List E) (h p : Nat) {q : Nat} (hq : q < (claims T p).length) :
    accE T a h p (q + 1) = a.getD ((claims T p).getD q 0) 0 * T.gamma.toList.getD ((claims T p).getD q 0 * T.nBlocks + h) 0 + accE T a h p q := by
  rw [accE, List.take_add_one, List.getElem?_eq_getElem hq, List.map_append, List.sum_append, List.getD_eq_getElem _ _ hq]
  simp [accE, add_comm]

/-- **A new element is the sum over all the claims of its pattern.** -/
theorem patternWeights_sum (T : Tms) (a : List E) {h p : Nat} (hh : h < T.nBlocks) (hp : p < T.patterns.length) :
    (T.patternWeights a.toArray).getD (T.patterns.length * h + p) 0 = accE T a h p (claims T p).length := by
  rw [Nat.mul_comm, ProverAsm.Model.Whir.StackOpen.patternWeights_getD T _ h p hh hp, accE, List.take_length, claims, List.getD_eq_getElem _ _ hp]
  simp [ProverAsm.Model.Whir.StackOpen.Terms.gammaAt, Array.getD_eq_getD_getElem?]

theorem liftPatterns_ok [Kraken.Labels] (A : LiftPatternsAt) (T : Tms) (a : List E) : (liftPatternsJob A T a).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, h11, h12, t⟩, hp, ⟨n1, n2, n3, n4⟩, hs⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 24 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange A.tp 136 p) ↦ hr p (.inr (.inr (.inl hp)))
    refine ⟨⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
      word_agree R3 n3 8 (by decide) h5, word_agree R3 n3 16 (by decide) h6, word_agree R3 n3 56 (by decide) h7, word_agree R3 n3 64 (by decide) h8,
      word_agree R3 n3 120 (by decide) h9, word_agree R3 n3 128 (by decide) h10,
      fun i hi ↦ by rw [R3 _ (by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi)]; exact hm i hi,
      es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inl hp))))) h11,
      es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))) h12,
      ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))) (by decide) t.1, t.2⟩⟩, fun i hi ↦ ?_,
      ⟨n1, n2, n3, n4⟩, hs⟩
    obtain ⟨p1, p2, p3, p4⟩ := hp i hi
    have Ri := fun p (hp : InRange (A.pp + BitVec.ofNat 64 (120 * i + 32)) 16 p) ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hp⟩))))))
    have Rc := fun p (hp : InRange (A.cps i) (8 * (claims T i).length) p) ↦
      hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hp⟩)))))))
    have Ni : NoWrap (A.pp + BitVec.ofNat 64 (120 * i + 32)) 16 := noWrap_sub n4 (by omega)
    exact ⟨word_agree0 Ri Ni (by decide) p1, word_agree Ri Ni 8 (by decide) p2, p3, fun q hq ↦ word_agree Rc p3 _ (by omega) (p4 q hq)⟩

theorem mapped_range {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have := h (q - a).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **What a claim reads is mapped.** -/
theorem liftPatterns_mapped [Kraken.Labels] {A : LiftPatternsAt} {T : Tms} {a : List E} (d : DataMem) (h : (liftPatternsJob A T a).ChunkInv d)
    (q : BitVec 64) (hq : (liftPatternsJob A T a).Reads q) : (d.get? q).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, h11, h12, t⟩, hp, -⟩ := h.src
  rcases hq with hq | hq | hq | hq | hq | hq | ⟨i, hi, hq⟩ | ⟨i, hi, hq⟩ | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_words (n := 2) h2 ⟨⟨_, h3⟩, ⟨_, h4⟩, trivial⟩ hq
  · exact mapped_range hm hq
  · exact mapped_bytes h11.2 (by rw [es_length]; exact hq)
  · exact mapped_bytes h12.2 (by rw [es_length]; exact hq)
  · exact mapped_words (n := 1) (hp i hi).1 ⟨⟨_, (hp i hi).2.1⟩, trivial⟩ hq
  · have hq' : (q - A.cps i).toNat < 8 * (claims T i).length := hq
    refine mapped_word ((hp i hi).2.2.2 ((q - A.cps i).toNat / 8) (by omega)) ?_
    show (q - (A.cps i + BitVec.ofNat 64 (8 * ((q - A.cps i).toNat / 8)))).toNat < 8
    generalize hx : (q - A.cps i).toNat / 8 = x at hq' ⊢
    have hx' : (BitVec.ofNat 64 (8 * x)).toNat = 8 * x := toNat_ofNat_of (by omega)
    bv_omega
  · exact mapped_bytes t.1 hq

end

end ProverX64V3Clmul.Whir.LiftPatterns
