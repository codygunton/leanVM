module

public import ProverAsm.Contract.Prove.Form
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.Ranges

/-!
# The one form's words for this line's thread pool

`poolVocab`: `EnvVocab` from `PoolEnv` (`Contract/Prove/Dispatch.lean`). `leaves_of_once`: `execute_once`'s
postcondition gives `Leaves`, so a caller of it can meet the form.
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM.Prover ProverAsm.Model.Orch
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The words for this line's pool**, `I` what the link and the loader fix (`EnvVocab.Image`). -/
def poolVocab [Kraken.Labels] (I : PoolEnv → Nat → MachineData → Prop) : EnvVocab where
  Env := PoolEnv
  threads E := E.threads
  lines E := E.sc.blocks E.T
  On E cell tb off := E.On cell tb off
  State E σ d := ∀ m : MachineData, m.dmem = d → E.State σ m
  Reads E d p := E.Reads d p
  Writes E d p := E.Writes d p
  Same E E' := E.T ≤ E'.T ∧ (∀ i < E.T, E'.sc.tbs i = E.sc.tbs i) ∧
    (E.up = true → E'.up = true ∧ ∀ i, 0 < i → i < E.T → E'.thr i = E.thr i)
  Image := I

/-- **`execute_once` leaves what the form asks** (`Leaves`): given the `Vec`'s buffer at the call, it hands out the
slot's blocks and the `Vec`'s. -/
theorem leaves_of_once [Kraken.Labels] {I : PoolEnv → Nat → MachineData → Prop} {Trace Block : Type}
    {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {σ : RtState} {E : PoolEnv} {dt : Option GPowHdr} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}
    (h : ExecuteOncePostM XR rt S σ E dt x program seg m m') :
    ∃ σ' E' dt' ebl kbl,
      Leaves (poolVocab I) rt S σ σ' E E' dt dt'
        (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p)
        (vecBlock 200 (fieldOf m.dmem (reg m .r9) 0) (fieldOf m.dmem (reg m .r9) 1)) (ebl ++ kbl) m m' ∧
      SlotsKept σ' [(reg m .rdi, 296), (reg m .r9, 24)] ∧ TopologyAt E'.threads m'.dmem := by
  obtain ⟨σ', dt', hpost, hthr, hown, hlive, htab, hstep, hsrc, hdf, hhole, hslots, hkeep, E', o, -, ks, ebl, kbl,
    -, hof, hkb, hnext, hlines, hls, hnd, htoff, -⟩ := h
  obtain ⟨hth, hon, ⟨htop, hst⟩, hby, hwr, hsame⟩ := hnext
  obtain ⟨hsv, hinv, hla, hso, how, hgs⟩ := hpost
  have key : ∀ p, (InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ E.Writes m.dmem p ∨
      InRegions (vecBlock 200 (fieldOf m.dmem (reg m .r9) 0) (fieldOf m.dmem (reg m .r9) 1)) p ∨
      ProverX64V3Clmul.Hints.TableMem dt' p) →
      ((InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p) ∨ E.Writes m.dmem p ∨
        ProverX64V3Clmul.Hints.TableMem dt' p ∨
        InRegions (vecBlock 200 (fieldOf m.dmem (reg m .r9) 0) (fieldOf m.dmem (reg m .r9) 1)) p) := by
    rintro p (h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  refine ⟨σ', E', dt', ebl, kbl, ?_, hslots, htop⟩
  exact
    { post := ⟨hsv, hinv, hla, ProverAsm.Runtime.SameOutside.mono hso fun p hp ↦
          hp.imp_right (Or.imp_right (Or.imp_left (key p))),
        fun p hp ↦ (how p hp).imp_right (Or.imp_right (key p)), hgs⟩
      workers := hthr
      own := hown
      live := hlive
      keeps := hkeep
      out := by
        refine ⟨hnd, fun b hb ↦ ?_⟩
        by_cases h0 : b ∈ kbl ∧
            b ∈ vecBlock 200 (fieldOf m.dmem (reg m .r9) 0) (fieldOf m.dmem (reg m .r9) 1)
        · refine ⟨?_, hkb b h0.1 h0.2, fun i hi ↦ .inr (.inr ⟨b, .inl h0.2, ProverAsm.Runtime.inRange_add hi⟩)⟩
          have h2 := h0.2
          unfold vecBlock at h2
          split at h2
          · cases h2
          · rename_i hc
            rw [List.mem_singleton] at h2
            rw [h2]
            exact Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hc)
        · refine hof.2 b ?_
          rcases List.mem_append.1 hb with hb | hb
          · exact List.mem_append_left _ hb
          · exact List.mem_append_right _ (List.mem_filter.2 ⟨hb, decide_eq_true fun h1 ↦ h0 ⟨hb, h1⟩⟩)
      df := hdf
      hole := hhole
      table := htab
      step := hstep
      tableSrc := hsrc
      tableOff := htoff
      state := hst
      on := fun _ _ _ h ↦ ⟨hon.1.trans h.1, hon.2.1.trans h.2.1, hon.2.2.trans h.2.2⟩
      threads := hth
      bytes := hby
      writes := hwr
      lines := hlines
      lineSrc := hls
      same := hsame }

#guard_axioms leaves_of_once

end

end ProverAsm.Contract.Prove.Form
