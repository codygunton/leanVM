module

public import ProverX64V3Clmul.Shim.C12.PowersSafeStatement
public import ProverX64V3Clmul.Pool.GPowers.Local
public import ProverAsm.Runtime.SlotJob

/-!
# C12.12: `g_powers`'s claims are safe on the machine

`powersClaimsSafe_slots`: `powersClaimsSafe`'s conclusion `D.SlotsOk` fails for the slot `WORKER_ID`'s word, which its hypotheses allow.

`powersClaimsSafeAt_holds`: the trampoline's confined walk (`gPowers_run`) makes the job a `LocalJob`
(`ClaimRunIn.localJob`), which is safe (`LocalJob.safe`). At the END the claims tile the tasks and each wrote its chunks'
words (`gPowersEff gWord`), so every word of the buffer is `gWord j`; the runtime's step (`RtStep`) gives `RtAt` and keeps
the buffer's block live, as the buffer is off the scratches' lines (`JobOk.off`).
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers

public section

/-- **`D.SlotsOk` does not follow from `powersClaimsSafe`'s hypotheses**: with `WORKER_ID`'s word at `cell` as a slot, it fails. -/
theorem powersClaimsSafe_slots [Kraken.Labels] (rt : Runtime) (S T off : Nat) (tbs : Nat → BitVec 64) (job : Job)
    (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (stk : Nat → BitVec 64)
    (mem : DataMem) (priv : BitVec 64 → Prop) :
    ¬ (⟨rt, S, T, tbs, off, job, cell, σ, lines, 0, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs off cell σ lines m, (· = cell), priv, fun _ ↦ False⟩ : Disp).SlotsOk := fun h ↦
  (h cell (.inl rfl)).2.2.1 (.inl (by simp [InRange]))

/-- A tiling of the tasks from `c` to `n` has a claim of each task `t` in between. -/
private theorem tiles_cover {T : Nat} : ∀ {c n : Nat} {cs : List Claim}, Tiles T c n cs → ∀ t, c ≤ t → t < n →
    ∃ x ∈ cs, x.start ≤ t ∧ t < x.stop
  | c, n, [], h, t, hc, hn => absurd h (by simp only [Tiles]; omega)
  | c, n, x :: xs, ⟨hs, _, _, _, ht⟩, t, hc, hn => by
    by_cases hx : t < x.stop
    · exact ⟨x, List.mem_cons_self, by omega, hx⟩
    · obtain ⟨y, hy, h⟩ := tiles_cover ht t (by omega) hn
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- **The buffer's words**: memory that holds `gByte gWord base` on the buffer holds `gWord j` at word `j`. -/
private theorem words_of_bytes {M : DataMem} {base : BitVec 64} {n : Nat} (hb : base.toNat + 8 * n < 2 ^ 64)
    (h : ∀ p, InRange base (8 * n) p → M.get? p = some (gByte gWord base p)) {j : Nat} (hj : j < n) :
    WordAt M (base + BitVec.ofNat 64 (8 * j)) 8 (gWord j).toNat := by
  refine wordAt_of_digits (BitVec.isLt (gWord j)) fun i hi ↦ ?_
  have ha : base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (8 * j + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk : (base + BitVec.ofNat 64 (8 * j + i) - base).toNat = 8 * j + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, h _ (by simp only [InRange]; rw [hk]; omega), gByte, hk]
  congr 2
  · congr 1; omega
  · omega

/-- **C12.12: `g_powers`'s claims are safe on the machine**, and at the END the buffer holds the
words `gWord j`, in a live block, with the runtime in place. -/
theorem powersClaimsSafeAt_holds [Host] (k : Nat) (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
    (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop) :
    powersClaimsSafeAt k rt S T off n cap σ lines tbs m cell data vt e v base slot priv := by
  unfold powersClaimsSafeAt
  intro job hp hS _ hn hcap hlive _ hinv _ hcell stk mem P D E hB hJ
  have hb : base.toNat + 8 * n < 2 ^ 64 := hinv.2.2.2.2.2.2.2.1
  have h0 := gPowers_confined gWord (cell := cell) hb fun i hi ↦ (hcell i hi).1
  have hc : Confined (gPowersEff gWord base n) (gPowersW base n) (fun _ ↦ GPowersR data e v) cell :=
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left False.elim),
      fun c i hi ↦ ⟨(h0.2.2 c i hi).1, (hcell i hi).2⟩⟩
  have hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, gPowersW base n c q →
      ¬ gPowersW base n c' q ∧ ¬ GPowersR data e v q := by
    refine fun c c' _ _ hra q hw ↦ ⟨fun hw' ↦ ?_, fun hr ↦ gPowersR_off hinv hr (inTasks_buf hw)⟩
    simp only [gPowersW, InTasks] at hw hw'
    rcases hra with h | h
    · have := gLo_mono n h; omega
    · have := gLo_mono n h; omega
  have L := ClaimRunIn.localJob (D := D) E hB P (gPowers_run hp rt hS data vt e v base n cell _) hc hap hJ
    fun c d _ hag hm ↦ gPowersInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm
  obtain ⟨X, I, fp, h⟩ := L.safe (E.ok P)
  refine ⟨X, I, fp, h.post_mono fun γ M hpost ↦ ?_⟩
  obtain ⟨cs, gs, lines', ht, hQ, -, -, hstep, -⟩ := hpost
  -- Every byte of the buffer is in a claim's chunks, which hold the claim's words.
  have hbyte : ∀ p, InRange base (8 * n) p → M.get? p = some (gByte gWord base p) := by
    intro p hp
    have hk : (p - base).toNat < 8 * n := hp
    obtain ⟨x, hx, hxs, hxt⟩ := tiles_cover ht ((p - base).toNat / 8 / 4096) (Nat.zero_le _) (by
      show _ < (n + 4096 - 1) / 4096
      omega)
    have hw : gPowersW base n x p := by
      simp only [gPowersW, InTasks, gLo]
      omega
    rw [(hQ x hx).1.2 p hw, get?_gPowersEff gWord hb, ite_eq_left (show InTasks base n x.start x.stop p from hw)]
  refine ⟨hstep.1, hstep.2.2.2.1 _ hlive fun i hi he ↦ ?_, fun j hj ↦ words_of_bytes hb hbyte hj⟩
  -- The buffer's block is no scratch's line: its first byte is off the runtime's state.
  have hoff := (hJ.off base (.inl (by simp only [InRange, BitVec.sub_self, BitVec.toNat_zero]; omega))).2.2.2
  exact hoff.2.2 i hi (.inr (by rw [← he]; simp only [InRange, BitVec.sub_self, BitVec.toNat_zero]; omega))

#guard_axioms powersClaimsSafe_slots
#guard_axioms powersClaimsSafeAt_holds

end

end ProverFVDraft.Runtime
