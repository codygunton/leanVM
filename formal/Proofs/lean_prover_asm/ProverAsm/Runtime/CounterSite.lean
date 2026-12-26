module

public import ProverAsm.Runtime.DrainCounter

/-!
# The pool's counter at a dispatch site (untrusted)

What a site that calls `drain` proves of the pool's counter (`CounterSep`, `CounterRoom`), from the facts a dispatch
has: the `Pool` at `p` between two dispatches (`PoolPre`), no scratch line on it, the job's bytes `J` off it, and the
thread count's bound (`TopologyAt`).

- `ctr_pool`: the counter's 8 bytes are bytes of the `Pool`, so every fact below is of the `Pool`'s bytes.
- `PoolPre.offRt`: the `Pool` is off the memory the runtime may change (`own`, mapped by `PoolAt`, off the lines)
  and off `WORKER_ID` (`cellApart`).
- `CounterOffJ`: the counter off the job's bytes `J`, the runtime's changeable memory and `WORKER_ID`, which a site
  lemma asks of its caller (`counterOffJ_of_pool`: from the `Pool`'s bytes off all three).
- `CounterOffJ.off`: `CounterOff` for a job whose claims write bytes of `J` and whose invariant reads only `J` (what
  it needs mapped stays mapped).
- `counterSep_of_off_rb`: `CounterSep` from `CounterOff`, for a job whose claims read, or that renames blocks.
- `CounterOffJ.job`: `CounterSep`'s part on the job (its bytes, heap, invariant and readiness), for an invariant and a
  readiness that read only `J`.
- `CounterSep.footprints`: `CounterSep` for a job's footprints from the job's part alone, the kit's form.
- `chunks_le`: a job of `⌈L / w⌉` tasks has at most `L`.
- `counterRoom_of_topology`: room from `T < 2 ^ 32` and at most `2 ^ 63` tasks.
-/

namespace ProverAsm.Runtime.DrainCounter

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The pool's counter is a byte of the `Pool`. -/
theorem ctr_pool {p q : BitVec 64} (hq : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  unfold InRange at hq ⊢
  unfold poolCounter at hq
  unfold poolBytes
  have : (q - p).toNat = (q - (p + BitVec.ofNat 64 128)).toNat + 128 := by bv_omega
  omega

section
variable [Kraken.Labels] {T n : Nat} {cell p : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {W R : Claim → BitVec 64 → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {Inv : DataMem → Prop}
  {Ready : Claim → DataMem → Prop} {m : MachineData}

/-- **The `Pool` is off the memory the runtime may change and off `WORKER_ID`**, in memory `d` that keeps the mapped
bytes of the dispatch's `d0`, with two threads or more: none of the runtime's and data memory (`PoolPre`), and on no worker's scratch line. -/
theorem _root_.ProverAsm.Runtime.PoolPre.offRt {wp it : BitVec 64} {d0 d : DataMem}
    (h : PoolPre p wp T it cell σ d0) (hT : 2 ≤ T) (hk : Kept d0 d)
    (hL : ∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → ¬ InRange p poolBytes q) :
    ∀ q, InRange p poolBytes q → ¬ RtMem σ T lines d q ∧ ∀ i < 8, q ≠ cell + BitVec.ofNat 64 i := by
  intro q hq
  have hm : PoolMem p wp T d0 q := ⟨hT, .inl hq⟩
  refine ⟨?_, fun i hi e ↦ h.cellApart i hi (e ▸ hm)⟩
  rintro (ho | hn | ⟨i, hi, hl⟩)
  · exact h.own q hm ho
  · have hs := hk q (h.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hm)
    rw [Option.isNone_iff_eq_none.mp hn] at hs
    cases hs
  · exact hL i hi q hl hq

/-- **The counter of the `Pool` at `p` off a job's bytes `J`**, in memory `d`: no byte of it is one of `J`, memory the
runtime may change (`RtMem`), or `WORKER_ID`'s (its 8 bytes at `cell`). A fact of the site's memory alone: it names no
precondition of `drain` and no route. -/
def CounterOffAt (T : Nat) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (J : BitVec 64 → Prop) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ q, InRange (p + BitVec.ofNat 64 poolCounter) 8 q →
    ¬ J q ∧ ¬ RtMem σ T lines d q ∧ ∀ i < 8, q ≠ cell + BitVec.ofNat 64 i

/-- `CounterOffAt` at `drain`'s entry `m`, the `Pool` at RDI. A site lemma asks it of its caller, whose dispatch has
the `Pool` (`counterOffJ_of_pool`). -/
def CounterOffJ (T : Nat) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (J : BitVec 64 → Prop) (m : MachineData) : Prop :=
  CounterOffAt T cell σ lines J (reg m .rdi) m.dmem

omit [Kraken.Labels] in
/-- `CounterOffJ` from the `Pool`'s bytes off the runtime and `WORKER_ID` (`PoolPre.offRt`) and off the job's. -/
theorem counterOffJ_of_pool (hdi : reg m .rdi = p)
    (hrt : ∀ q, InRange p poolBytes q → ¬ RtMem σ T lines m.dmem q ∧ ∀ i < 8, q ≠ cell + BitVec.ofNat 64 i)
    (hJ : ∀ q, InRange p poolBytes q → ¬ J q) : CounterOffJ T cell σ lines J m := by
  subst hdi
  exact fun q hq ↦ ⟨hJ q (ctr_pool hq), hrt q (ctr_pool hq)⟩

/-- **`CounterOff` from `CounterOffJ`**: every claim writes bytes of `J`, and the invariant reads only `J`, what it
needs mapped staying mapped. -/
theorem CounterOffJ.off (h : CounterOffJ T cell σ lines J m) (hW : ∀ c, ClaimOf T n c → ∀ q, W c q → J q)
    (hInv : ∀ d d', Inv d → Kept d d' → (∀ q, J q → d'.get? q = d.get? q) → Inv d') :
    CounterOff T n cell σ lines J W Inv m :=
  ⟨fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2, fun c hc hw ↦ (h q hq).1 (hW c hc q hw)⟩,
    fun d d' hi hk hs ↦ hInv d d' hi hk fun q hq ↦ hs q fun hc ↦ (h q hc).1 hq⟩

/-- **`CounterSep`'s part on the job**, with no footprint and nothing renamed: from `CounterOffJ` and the counter off
the job's heap, for an invariant and a readiness that read only `J`, what they need mapped staying mapped. -/
theorem CounterOffJ.job (h : CounterOffJ T cell σ lines J m)
    (hH : ∀ b ∈ H m.dmem, ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ InRange b.1 b.2 q)
    (hInv : ∀ d d', Inv d → Kept d d' → (∀ q, J q → d'.get? q = d.get? q) → Inv d')
    (hReady : ∀ c, ClaimOf T n c → ∀ d d', Ready c d → Kept d d' → (∀ q, J q → d'.get? q = d.get? q) →
      Ready c d') :
    CounterSep T n cell σ lines J H (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ ↦ False) Inv
      Ready m :=
  ⟨fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2, fun b hb ↦ hH b hb q hq, fun _ _ ↦ ⟨id, id⟩, fun _ ↦ id, id⟩,
    fun d d' hk hs ↦ ⟨fun hi ↦ hInv d d' hi hk fun q hq ↦ hs q fun hx ↦ (h q hx).1 hq,
      fun c hc hr ↦ hReady c hc d d' hr hk fun q hq ↦ hs q fun hx ↦ (h q hx).1 hq⟩⟩

/-- `CounterSep` for a site's job with no heap, reads `R` and renamed blocks `B`, always ready, from `CounterOff` and
the counter off the claims' reads and the renamed blocks. Its readiness is `True`, so the readiness clause holds
trivially here: this proves nothing for a job with another readiness. -/
theorem counterSep_of_off_rb (h : CounterOff T n cell σ lines J W Inv m)
    (hR : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q →
      (∀ c, ClaimOf T n c → ¬ R c q) ∧ ∀ d, ¬ B d q) :
    CounterSep T n cell σ lines J (fun _ ↦ []) W R B (fun _ ↦ False) Inv (fun _ _ ↦ True) m :=
  ⟨fun q hq ↦ ⟨(h.1 q hq).1, (h.1 q hq).2.1, (h.1 q hq).2.2.1, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun c hc ↦ ⟨(h.1 q hq).2.2.2 c hc, (hR q hq).1 c hc⟩, (hR q hq).2, id⟩,
    fun d d' hk hs ↦ ⟨fun hi ↦ h.2 d d' hi hk hs, fun _ _ _ ↦ trivial⟩⟩

/-- **`CounterSep` for a job's footprints**, from the job's part (its bytes, heap, invariant and readiness, with no
footprint and nothing renamed) and the counter off the claims' footprints, the renamed blocks and the pointer
words. -/
theorem CounterSep.footprints
    (h : CounterSep T n cell σ lines J H (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ ↦ False) Inv
      Ready m)
    (hW : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q →
      (∀ c, ClaimOf T n c → ¬ W c q ∧ ¬ R c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    CounterSep T n cell σ lines J H W R B P Inv Ready m :=
  ⟨fun q hq ↦ ⟨(h.1 q hq).1, (h.1 q hq).2.1, (h.1 q hq).2.2.1, (h.1 q hq).2.2.2.1, (hW q hq).1, (hW q hq).2.1,
    (hW q hq).2.2⟩, h.2⟩

omit [Kraken.Labels] in
/-- `L` elements make at most `L` chunks of `w`. -/
theorem chunks_le {L w : Nat} (hw : 0 < w) : (L + w - 1) / w ≤ L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · refine Nat.div_le_of_le_mul ?_
    have h1 : w * L = w * (L - 1) + w := by rw [← Nat.mul_succ]; congr 1; omega
    have h2 : 1 * (L - 1) ≤ w * (L - 1) := Nat.mul_le_mul_right _ hw
    omega

/-- **Room for the counter** from `0`: the thread count is below `2 ^ 32` (`TopologyAt`), and the dispatch has at
most `2 ^ 63` tasks. -/
theorem counterRoom_of_topology {d : DataMem} (ht : TopologyAt T d) (hn : n ≤ 2 ^ 63) : CounterRoom T n 0 := by
  obtain ⟨_, _, _, _, _, _, _, hT⟩ := ht
  have h1 : (T + 1) * claimBatchMax ≤ 2 ^ 32 * 4096 := Nat.mul_le_mul_right 4096 hT
  exact ⟨Nat.zero_le _, Nat.lt_of_le_of_lt (Nat.add_le_add hn h1) (by decide)⟩

end

end

end ProverAsm.Runtime.DrainCounter
