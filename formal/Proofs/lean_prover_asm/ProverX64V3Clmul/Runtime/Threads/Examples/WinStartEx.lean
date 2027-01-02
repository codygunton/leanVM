import ProverX64V3Clmul.Runtime.Threads.Examples.WinSetupEx

/-!
# `WinStart` and `WinRely` at the example's start (threads, the examples)

At moment `0` of the example's run (`w = 0`, no worker in its start): the buffers empty, the entry word closed, no
worker joined (`PoolAt`, `CW`), the worker on its parking path at its futex wait (`ParkStart0`: `PPos`'s wait case,
its `Thread`'s count `3`, `CURRENT` its `Thread` plus 16). `WinRely` holds with no worker starting. `ParkFeet`
(`hPF0`) stays a premise here: its `hlib` is `LibOffProg`, false at the recorded host (`libOff_not_syscall`), until the
pool takes `LibOffInstr`.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {k : Nat} {rt : Runtime} {g0 : G} {t0 : Thr MachineState}

omit [Host] in
theorem fillW_skip {a : BitVec 64} {v : Nat → UInt8} {n : Nat} (d : DataMem) (hn : n ≤ 2 ^ 64) {q : BitVec 64}
    (h : ¬ (q - a).toNat < n) : (fillW a v n d).get? q = d.get? q := by
  rw [fillW_get a v d n hn]
  simp only [h, ite_false]

/-- **A word of the pool at the start**, from its bytes. -/
theorem pool_word {o v : Nat} (ho : o + 8 ≤ 640) (hv : v < 2 ^ 64) (hb : ∀ i < 8, poolB (o + i) = byteOf v i) :
    WordAt (wMem (wCyc k rt g0) dEx) (wL.p + BitVec.ofNat 64 o) 8 v := by
  have := wordAt_of_bytes (d := wMem (wCyc k rt g0) dEx) (a := wL.p + BitVec.ofNat 64 o) (v := v) (n := 8)
    fun i hi ↦ by
      have hoff := pool_off (k := k) (rt := rt) (g0 := g0) (i := o + i) (by omega)
      rw [add_ofNat, wMem_off _ _ (fun h' ↦ hoff (.inl h')) (fun h' ↦ hoff (.inr h')), dEx,
        fillW_at _ (by decide) (by omega), hb i hi]
  rwa [Nat.mod_eq_of_lt (by simpa using hv)] at this

/-- The entry word is closed at the start. -/
theorem entry0 : WordAt (wMem (wCyc k rt g0) dEx) (wL.p + 256#64) 8 (2 ^ 63) :=
  pool_word (k := k) (rt := rt) (g0 := g0) (o := 256) (by decide) (by norm_num) fun i hi ↦ by
    have h : (256 ≤ 256 + i ∧ 256 + i < 264) = True := eq_true ⟨by omega, by omega⟩
    unfold poolB; simp only [h, ite_true, Nat.add_sub_cancel_left]

/-- **The worker's `Thread`'s count `3`** at the start. -/
theorem count0 : WordAt (wMem (wCyc k rt g0) dEx) (wL.record 1) 8 3 := by
  have := wordAt_of_bytes (d := wMem (wCyc k rt g0) dEx) (a := wL.record 1) (v := 3) (n := 8) fun i hi ↦ by
    have h1 : ¬ InRange (wframe (wCyc k rt g0).f.sp) 80 (wL.record 1 + BitVec.ofNat 64 i) := by
      simp only [wCyc, wpf, wsp0, wL, ite_true, InRange, wframe]; bv_omega
    have h2 : ¬ InRange (wCyc k rt g0).pk 4 (wL.record 1 + BitVec.ofNat 64 i) := by
      simp only [Cyc.pk, wCyc, wL, ite_true, InRange]; bv_omega
    rw [wMem_off _ _ h1 h2, dEx, fillW_skip _ (by decide) (by simp only [wL, ite_true]; bv_omega),
      fillW_skip _ (by decide) (by simp only [wL, ite_true]; bv_omega), fillW_at _ (by decide) (by omega)]
    simp [recB, hi]
  simpa using this

/-- **`CURRENT` holds the worker's `Thread` plus 16** at the start. -/
theorem current0 (hco : CurIn (addrOf currentDtpoffLabel)) :
    WordAt (wMem (wCyc k rt g0) dEx) (wcura 1) 8 (wL.record 1 + 16#64).toNat := by
  unfold CurIn at hco
  have := wordAt_of_bytes (d := wMem (wCyc k rt g0) dEx) (a := wcura 1) (v := (wL.record 1 + 16#64).toNat) (n := 8)
    fun i hi ↦ by
      have h1 : ¬ InRange (wframe (wCyc k rt g0).f.sp) 80 (wcura 1 + BitVec.ofNat 64 i) := by
        simp only [wCyc, wpf, wsp0, wcura, Start.blockOf, wL, ite_true, InRange, wframe]
        generalize addrOf currentDtpoffLabel = co at hco; bv_omega
      have h2 : ¬ InRange (wCyc k rt g0).pk 4 (wcura 1 + BitVec.ofNat 64 i) := by
        simp only [Cyc.pk, wCyc, wcura, Start.blockOf, wL, ite_true, InRange]
        generalize addrOf currentDtpoffLabel = co at hco; bv_omega
      rw [wMem_off _ _ h1 h2, dEx]
      rw [fillW_skip _ (by decide) (by
          simp only [wcura, Start.blockOf, wL, ite_true]; generalize addrOf currentDtpoffLabel = co at hco; bv_omega),
        fillW_skip _ (by decide) (by
          simp only [wcura, Start.blockOf, wL, ite_true]; generalize addrOf currentDtpoffLabel = co at hco; bv_omega),
        fillW_skip _ (by decide) (by
          simp only [wcura, Start.blockOf, wL, ite_true]; generalize addrOf currentDtpoffLabel = co at hco; bv_omega),
        fillW_at _ (by decide) hi]
  rwa [Nat.mod_eq_of_lt (by simpa using (wL.record 1 + 16#64).isLt)] at this

variable {r : Run (arch lib Call Spawn)}

theorem view0 (h0 : r.s 0 = parkS (wCyc k rt g0) t0 dEx) :
    (r.s 0).view (arch lib Call Spawn) 1 = wMem (wCyc k rt g0) dEx := by
  rw [h0]; simp [Sys.view, Arch.view, parkS]

/-- **`WinStart` at the example's start**, `w = 0`, no worker starting, with `ParkFeet` at horizon `0` (`hPF`). -/
theorem winStart_ex (E : ExHyp lib Call Spawn k rt g0) (h0 : r.s 0 = parkS (wCyc k rt g0) t0 dEx)
    (hI : ∀ n, CycInv lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) (parkS (wCyc k rt g0) t0 dEx) (r.s n))
    (hPF : ∀ j, 1 ≤ j → j < wL.T → ∀ Wf, ParkFeet Call k (r.after 0) wL rt j (wnum j) 0 (wsp0 j) Wf) :
    WinStart lib Call Spawn r wL rt k wsp0 wnum (wBo rt) (fun _ _ ↦ False) (fun _ _ _ ↦ False) (fun _ ↦ False) 0 := by
  have hs0 : (r.after 0).s 0 = parkS (wCyc k rt g0) t0 dEx := h0
  have hmem : ((r.after 0).s 0).mem = wMem (wCyc k rt g0) dEx := by rw [hs0]; rfl
  have hent : (wordsAt ((r.after 0).s 0).mem wL.p).entry = 2 ^ 63 := by rw [hmem]; exact entry0.2
  have hcl : Closed (wordsAt ((r.after 0).s 0).mem wL.p).entry := by rw [hent]; exact Nat.le_refl _
  have hj0 : joinedAny (fun j ↦ JoinedH (r.after 0) wL.p j 0) wL.T = 0 :=
    joinedAny_zero_iff.mpr fun _ _ _ h ↦ h
  have hbuf : ∀ j, ((r.after 0).s 0).buf j = [] := fun j ↦ by rw [hs0]; rfl
  have hbc : BufC (fun j ↦ JoinedH (r.after 0) wL.p j 0) wL.T wL.p ((r.after 0).s 0) :=
    { workers := fun j _ g hg ↦ by rw [hbuf j] at hg; cases hg
      one := fun g hg ↦ by rw [hbuf 0] at hg; cases hg
      shape := .inl (by rw [hbuf 0]; simp [wordEnts])
      quiet := fun h ↦ absurd (by rw [hbuf 0]; simp [wordEnts]) h }
  refine
    { h0 := fun j g hg ↦ by rw [hbuf j] at hg; cases hg
      gs := fun h ↦ absurd hcl h
      P0 := ⟨hbc, .inr ⟨hcl, hj0⟩⟩
      cw := ⟨by rw [hs0]; simp [parkS], by rw [hbuf 0]; rfl, hcl, hj0⟩
      hb0e := fun j _ _ ↦ bufIn_nil (hbuf j)
      hPF0 := hPF
      hPS0 := fun j h1 h2 _ _ ↦ ?_
      hSt := fun _ h ↦ h.elim
      hthr := fun _ h ↦ h.elim
      hfK := fun _ h ↦ h.elim }
  obtain rfl := worker_one h1 h2
  have hv : Vw (r.after 0) 1 0 = wMem (wCyc k rt g0) dEx := view0 h0
  have ht : ((r.after 0).s 0).thr 1 = some ⟨wSt (wCyc k rt g0), (wL.tls 1).1, .asleep (wCyc k rt g0).pk⟩ := by
    rw [hs0]; simp [parkS, wCyc]
  refine ⟨?_, 0#64, 2, by decide, by decide, ?_, ⟨3, hv ▸ count0, by decide, by decide⟩, hv ▸ current0 E.hco⟩
  · rintro ⟨t, ht', hb⟩
    obtain ⟨t'', ht'', hnb⟩ := cpos_back E.hsys E.hT E.hp rfl (hI 0).pos
    have h1' : (r.s 0).thr 1 = some t := ht'
    rw [show (wCyc k rt g0).i = 1 from rfl, h1'] at ht''
    cases ht''
    exact hnb hb
  · refine .wait _ ht (.inr ⟨_, rfl⟩) rfl (hbuf 1) ?_ ?_
    · rw [hv]; exact (wSt_futV (wCyc k rt g0) dEx (wLay0 k rt g0)).1
    · show WordAt (Vw (r.after 0) 1 0) (wL.record 1) 8 (2 + 1)
      rw [hv]; exact count0

/-- **`WinRely` with no worker starting.** -/
theorem winRely_ex (Hz : Nat → Prop) :
    WinRely lib Call Spawn r wL k wsp0 wnum (wBo rt) (fun _ _ ↦ False) (fun _ _ _ ↦ False) (fun _ ↦ False) 0 Hz :=
  ⟨fun _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

end

end ProverAsm.Threads.Examples
