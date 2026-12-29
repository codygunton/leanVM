module

public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverAsm.Heavy

/-!
# `g_powers`'s dispatch from the pool's one contract (x86-64)

`gPowers_dispatch`: the dispatch of `g_powers`'s job under `DrainSpecMachine`, from the trampoline's confined walk
(`gPowers_run`), from the opening of the dispatch to the end of the site's wait.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool

public section

/-- **The job's invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem gPowersInv_of_mapped [Kraken.Labels] {data e v base : BitVec 64} {n : Nat} {d d' : DataMem}
    (h : GPowersInv data e v base n d) (hag : ∀ p, GPowersR data e v p → d'.get? p = d.get? p)
    (hm : ∀ p, GPowersJ data e v base n p → (d'.get? p).isSome) : GPowersInv data e v base n d' := by
  obtain ⟨h0, h1, h2, h3, h4, hv, -, hb, hc, hca, hw, hcb⟩ := h
  have hwd : ∀ {a : BitVec 64} {x : Nat}, a ∈ gPowersWords data e v → WordAt d a 8 x → WordAt d' a 8 x := fun ha hx ↦
    hx.of_agree fun i hi ↦ hag _ (.inl ⟨_, ha, inRange_ofNat hi (by decide)⟩)
  exact ⟨hwd (by simp [gPowersWords]) h0, hwd (by simp [gPowersWords]) h1, hwd (by simp [gPowersWords]) h2,
    hwd (by simp [gPowersWords]) h3, hwd (by simp [gPowersWords]) h4, hv, fun i hi ↦ hm _ (.inl (inRange_ofNat hi
        (by omega))), hb,
    hc.of_agree fun i hi ↦ hag _ (.inr (inRange_ofNat hi (by decide))), hca, hw, hcb⟩

/-- What the trampoline reads is off its buffer. -/
theorem gPowersR_off [Kraken.Labels] {data e v base : BitVec 64} {n : Nat} {d : DataMem}
    (h : GPowersInv data e v base n d)
    {q : BitVec 64} (hq : GPowersR data e v q) : ¬ InRange base (8 * n) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hw, hcb⟩ := h
  have hoff : ∀ {a : BitVec 64} {N : Nat}, InRange a N q → q = a + BitVec.ofNat 64 (q - a).toNat := fun {a N} _ ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases hq with ⟨a, ha, hq⟩ | hq
  · rw [hoff hq]
    exact (hw a ha).2 _ hq
  · rw [hoff hq]
    exact hcb _ hq

/-- **`g_powers`'s dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's
wait. -/
theorem gPowers_dispatch [Host] {k : Nat} (hp : Placed Closure0Closure0.code k) {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) (hS : 40 ≤ S) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {data vt e v base : BitVec 64} {n : Nat}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (gPowersJob data vt n) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : GPowersInv data e v base n m.dmem)
    (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i) ∧ ¬ GPowersR data e v
        (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (gPowersJob data vt n) cell σ lines 0 m slot priv stop stk mem)
      (GPowersJ data e v base n) (fun _ ↦ GPowersR data e v) (gPowersW base n)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (gPowersJob data vt n) 0 (gPowersEff gWord base n)
          (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hb : base.toNat + 8 * n < 2 ^ 64 := hinv.2.2.2.2.2.2.2.1
  have h0 := gPowers_confined gWord (cell := cell) hb fun i hi ↦ (hcell i hi).1
  refine (gPowers_run hp rt hS data vt e v base n cell stop).dispatch hd hA
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left False.elim), fun c i hi ↦ ⟨(h0.2.2 c i hi).1,
        (hcell i hi).2⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨fun hw' ↦ ?_, fun hr ↦ gPowersR_off hinv hr (inTasks_buf hw)⟩) hJ
    fun c d _ hag hm ↦ gPowersInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm
  simp only [gPowersW, InTasks] at hw hw'
  rcases hra with h | h
  · have := gLo_mono n h; omega
  · have := gLo_mono n h; omega

#guard_axioms gPowers_dispatch

end

end ProverX64V3Clmul.Pool.GPowers
