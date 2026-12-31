/-
  LeanVM.Guest.PageCount.DigestCall

  Every halting run of the guest comes to `main`'s call of `statement_digest`.
-/

module

public import LeanVM.Guest.EndLoc
import LeanVM.Guest.EndFinal
import LeanVM.Guest.Sound
import LeanVM.Guest.SoundBase
import LeanVM.Guest.SoundFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.CoreLoc
import LeanVM.Guest.Bytecode
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Emit.Sound
import LeanVM.Guest.Emit.AtomSim
import all LeanVM.Guest.Emit.SoundGlue
import LeanVM.Guest.Emit.Glue.Fn0

/-!
# The run at `main`'s last call

`mainBodyL_of` gives `main`'s body on a halting run, each call located at the frame its callee was entered at. It does not say at which pc of `main` the run was.
The walk under it does: a block's claim (`Emit.BlockSim`) holds under any continuation that the run's arrival at the block's end gives. So the walk of a prefix of the body, with the arrival itself as the continuation, gives the pc.

- **`emit_prefix`**: the run of a function comes to the offset at which the emitter ends a prefix of the body that has no `ret`, and each cell that the emitter's scope holds to be `1` there holds `1`.
- **`guest_at_digestCall`**: on a valid execution, the run comes to `(g^12027, 1)`, where `main` starts its call of `statement_digest`, and cell 46 of `main`'s frame holds `1`.

The prefix is the statements before the first call of `statement_digest` in `main`'s body (`digestCallAt`). One kernel check (`main_prefix`) gives its end: offset 219, nothing pending. Both arms of `main` before the call are inside the prefix, so the run is not followed here.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.EmitFacts

/-- The emitter's state after the first `n` statements of function `j`'s body. -/
private noncomputable abbrev prefixSt (j : ℕ) (X : Ctx) (A : Choices) (n : ℕ) : St :=
  emitL X (locTrieFrom A.locs 0 .nil) A.fs (coreOf j).params.length ((coreOf j).body.take n)
    (init (coreOf j).params.length X.main A.fp0 A.sites)

/-- **The run comes to the end of a prefix of the body.** The facts of the cuts are premises (`hknown`), as the whole body gives them. -/
private theorem emit_prefix {j : ℕ} (hj : j < nFns) {X : Ctx} {A : Choices} (h : EmitAt j X A) {κ : ℕ} {L : MemoryImage κ} {fp : K} {k : ℕ}
    {Prog : Core.Program} {cert : FnId → Cert} {A' : FnId → K → List E → List E → Prop} (hκ : κ ≤ 32) (hfp : X.main = true → fp = 1)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L i) (Post Prog glob L cert A' i))
    (hjt : JTHolds glob L) (henv : EnvHolds L fp (certOf j).facts.entryEnv) (hpre : BndHolds L fp (certOf j).pre) (hmem : MemPre L fp (certOf j).mem)
    (hsem : SemHolds glob L fp (certOf j).sem) (hknown : ∀ i ≤ (certOf j).cuts.length, 0 < i → CutKn glob L fp (certOf j) i)
    (hsafe : SafeReached guestProgram L k ⟨addressOfIndex (fnOf j).entryPc, fp⟩) {n J : ℕ} (ce : cutEnd J (prefixSt j X A n) = true)
    (hn : Core.Stmt.noRetList ((coreOf j).body.take n) = true) :
    ∃ k', SafeReached guestProgram L k' ⟨addressOfIndex ((fnOf j).entryPc + (prefixSt j X A n).pc), fp⟩ ∧
      ∀ c, holds (prefixSt j X A n).sc c 1 = true → CellIs L fp c (.gp 0) := by
  obtain ⟨hX, hok, htab, hlocs, -, -, hret, har, hent, hs, hg, -⟩ := h
  simp only [retOk, Bool.and_eq_true] at hret
  have hrets := hret.1.1.2
  simp only [entryOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at hent
  obtain ⟨⟨⟨hlen, hcells⟩, -⟩, hfp0⟩ := hent
  set E := walkEnvC j X A L fp k Prog cert A' (fnOf j).code (fun _ ↦ True)
  have hsim : Sim E (init (coreOf j).params.length X.main A.fp0 A.sites) k :=
    sim_init le_rfl (by show SafeReached guestProgram L k ⟨addressOfIndex X.entry, fp⟩; rw [hX.1]; exact hsafe) fun hc ↦ by
      rcases hfp0 with h0 | h0
      · simp [has, h0] at hc
      · split at h0
        · rename_i hg
          exact henv _ _ hg
        · cases h0
  have hAg : Agrees E (Emit.run X (coreOf j) A) := agrees_run hok htab hjt
  -- the code agrees with the prefix's run, which the body's run extends
  have hP : EmitFacts.Grows (prefixSt j X A n) (Emit.run X (coreOf j) A) := by
    show EmitFacts.Grows _ (emitL X (locTrieFrom A.locs 0 .nil) A.fs (coreOf j).params.length (coreOf j).body _)
    conv_rhs => rw [← List.take_append_drop n (coreOf j).body]
    rw [emitL_append _ _ _ ce]
    exact grows_emitL _ _ _ _ _ _
  -- the prefix's calls and returns are the body's
  have hb : (retsL (certOf j).nret ((coreOf j).body.take n) && retsL (certOf j).nret ((coreOf j).body.drop n)) = true := by
    rw [← retsL_append, List.take_append_drop]; exact hrets
  have ha : (aritiesL ((certOf j).callees.map glob.sig) ((coreOf j).body.take n) &&
      aritiesL ((certOf j).callees.map glob.sig) ((coreOf j).body.drop n)) = true := by
    rw [← aritiesL_append, List.take_append_drop]; exact har
  rw [Bool.and_eq_true] at hb ha
  have hcuts : CutsBelow X L fp (fnOf j).code.length := by
    intro c hc _
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hX.cuts c hc)
    have hkn := hknown (i + 1) (by omega) (by omega)
    unfold CutKn at hkn
    rw [show (certOf j).cutAt (i + 1) = (certOf j).cuts[i] from nth_eq hi] at hkn
    exact hkn
  have hB := bodyHyps_of (n := (fnOf j).code.length) (kret := fun _ ↦ True) hj hX hlocs hlen hcells hs hg hκ hfp hC hjt hpre hmem hsem
    (fun _ _ ↦ ⟨fun _ _ _ _ ↦ trivial, fun _ ↦ trivial⟩) (fun _ _ _ _ _ _ ↦ trivial)
  rw [List.take_length] at hB
  have hall := blockSim_body hB _ ha.1 hb.1 _ k hcuts hsim (hAg.of_grows hP) (∃ k', Sim E (prefixSt j X A n) k') fun k' h ↦ ⟨k', h⟩
  obtain ⟨k', hs'⟩ := ((Core.holdsList_noRet _ hn _ _).mp ((holdsListQ_true _ _ _).mp hall)).2
  have hch : (prefixSt j X A n).chain = [] := by
    simp only [cutEnd, Bool.and_eq_true, List.isEmpty_iff] at ce
    exact ce.1.1.1
  refine ⟨k', ?_, fun c hc ↦ hs'.scope.one hc⟩
  rw [← hX.1]
  exact hs'.safe hch

end LeanVM.Guest.Emit

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Guest.Exec

/-- The statement is a call of `statement_digest`. -/
private def isDigestCall : Stmt → Bool
  | .call f _ _ => f == fn_idx% «statement_digest»
  | _ => false

/-- The position of `main`'s call of `statement_digest` in its body. -/
private noncomputable def digestCallAt : ℕ := (coreOf 1).body.findIdx isDigestCall

/-- **The statements of `main` before its call of `statement_digest`**: the emitter ends them at offset 219, nothing pending, cell 46 set to `1` on every path; and they have no `ret`. -/
private theorem main_prefix :
    (Emit.cutEnd 219 (Emit.prefixSt 1 Fn.«main».emitCtx Fn.«main».emitChoices digestCallAt) &&
      Nat.beq (Emit.prefixSt 1 Fn.«main».emitCtx Fn.«main».emitChoices digestCallAt).pc 219 &&
      Emit.holds (Emit.prefixSt 1 Fn.«main».emitCtx Fn.«main».emitChoices digestCallAt).sc 46 1 &&
      Stmt.noRetList ((coreOf 1).body.take digestCallAt)) = true := by
  decide +kernel

private theorem main_entry : (fnOf 1).entryPc + 219 = 12027 := by decide +kernel

/-- A halting run of the guest comes to `main`'s call of `statement_digest`, given B2. -/
private theorem at_digestCall_of_safe (hb2 : B2SoundL) {κ : ℕ} {L : MemoryImage κ} (h16 : minLogMem ≤ κ) (h32 : κ ≤ maxLogMem) {k : ℕ}
    (hs : Safe guestProgram L k ⟨addressOfIndex 0, 1⟩) :
    ∃ k', SafeReached guestProgram L k' ⟨addressOfIndex 12027, 1⟩ ∧ L.read (addressOfIndex 46) = some 1 := by
  obtain ⟨hjt, k1, hk1⟩ := safe_jumpTables hs
  have hlt : GlobLt L k1 := fun j ↦ (globSpec hb2 h16 h32 j).lt k1
  have hsafe : SafeReached guestProgram L k1 ⟨addressOfIndex mainEntry, 1⟩ := ⟨hk1, reach_jumpTables hjt⟩
  have hbody := hb2.mainL L h16 h32 hjt k1 hlt hsafe
  -- the body gives its prefixes, so the cut's facts
  have htake : ∀ n, Stmt.HoldsList (coreProgram.Rel L.read) L.read (valG L 1 (certOf 1)) ((coreOf 1).body.take n) True (fun _ ↦ True) := by
    intro n
    rw [← List.take_append_drop n (coreOf 1).body, holdsList_append] at hbody
    exact holdsList_mono (relL_le_rel _) _ (fun _ ↦ trivial) (fun _ _ ↦ trivial) hbody
  obtain ⟨henv, hpre, hmem, hsem, -, -, -⟩ := main_facts
  have hchk := main_prefix
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hend, hpc⟩, hone⟩, hnr⟩ := hchk
  obtain ⟨k', hr, h1⟩ := Emit.emit_prefix (by decide) Emit.Glue.emitAt1 (h32.trans (by decide)) (fun _ ↦ rfl) hlt (jtHolds_of hjt)
    (by rw [Facts.entryEnv, henv]; exact EnvHolds.nil) (by rw [hpre]; intro _ h; simp at h) (by rw [hmem]; intro _ h; simp at h)
    (by rw [hsem]; intro _ h; simp at h) (fun i hi h0 ↦ known_main expTablesSound hi h0 (htake _)) (by rw [fnOf_1]; exact hsafe) hend hnr
  rw [Nat.eq_of_beq_eq_true hpc, main_entry] at hr
  have h46 : L.read (1 * addressOfIndex 46) = some (ofK (addressOfIndex 0)) := h1 46 hone
  rw [one_mul, gpow_zero', ofK_one] at h46
  exact ⟨k', hr, h46⟩

public section

/-- **Every halting run of the guest comes to `main`'s call of `statement_digest`**: on a valid execution, the run from `(g^0, 1)` comes to pc 12027 of `main` at its frame `1` and halts from there, and cell 46 of the frame holds `1`. -/
theorem guest_at_digestCall {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    ∃ k, SafeReached guestProgram t.memory k ⟨addressOfIndex 12027, 1⟩ ∧ t.memory.read (addressOfIndex 46) = some 1 :=
  at_digestCall_of_safe (b2SoundL endPending_proved) hv.1.1 hv.1.2.1 (safe_of_validExecution hv)

end

end LeanVM.Guest.End
