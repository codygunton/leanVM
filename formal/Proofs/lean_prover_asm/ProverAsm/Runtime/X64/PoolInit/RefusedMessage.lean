module

public import ProverAsm.Runtime.X64.PoolInit.RefusedRun
public import ProverAsm.Runtime.X64.Eprint.PoolEntry
import ProverAsm.Heavy

/-!
# The message after a refused thread, from the closure's entry (x86-64)

`message_ends`: the hypothesis `MessageEnds` of `RefusedRun.lean`, from what the closure's entry has for `__eprint` (`StderrEntry`), and
`pool_message`. **Open**: the premise on `io::Error`'s `Display` (`ErrorShown`), whose code is not among the ingested functions.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Spawn ProverAsm.Runtime.Eprint ProverAsm.Runtime.Eprint.PoolSite

@[expose] public section

/-- **`io::Error`'s `Display` meets the contract of a message's argument**, at each place, for the errors that the closure makes here.

**The pinned code does not meet this premise.** For an error of the system it jumps through the word `OS_FUNCTIONS`, and `ArgOk` asks for the
contract in each memory, whatever that word is. What takes `ErrorShown` holds only for a premise that the real code does not meet. -/
def ErrorShown [Host] (rt : Runtime) (R : Retries rt) (Sa : Nat) (e : BitVec 64) (cst : List (BitVec 64 × List UInt8)) : Prop :=
  ∀ b r, RefusedError r → ArgOk rt Comes R.Lowers R.Left Sa e (errorArg b r cst)

/-- **What the message takes besides the closure's entry**: the code of `__eprint` and of what it calls, and the library's contracts. -/
structure MessageHyps [Host] (rt : Runtime) (Sc : Nat) (tb e : BitVec 64) (cst : List (BitVec 64 × List UInt8)) : Prop where
  eprint : ∃ ke, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code ke
  writer : ∃ kf ks ka ki, WriterCode kf ks ka ki
  number : ∃ kn kg kp, UsizeCode kn kg kp
  plt : PltJmp "__tls_get_addr"
  calls : ∃ S0 S1 Sa, 112 + S0 ≤ Sc ∧ 112 + Sa ≤ S0 ∧ 216 + S1 ≤ Sa ∧ TlsGetAddrSpec rt S0 tb ∧
    ∃ R : Retries rt, WriteCalls rt Comes R.Lowers S1 e ∧ ErrorShown rt R Sa e cst

/-- **`OS_FUNCTIONS` at the closure's entry**, from `StderrEntry`. -/
theorem osReady_of [Kraken.Labels] {Sc : Nat} {σ : RtState} {c P tb : BitVec 64} {m : MachineData} {cst : List (BitVec 64 × List UInt8)}
    (h : StderrEntry Sc σ c P tb m cst)
    (hs : ∀ q, InRange (gotAddr "pthread_attr_destroy") 8 q → ¬ InRange (addrOf hrkOsFunctions) 8 q) : OsReady Sc σ m :=
  let ⟨h1, h2, h3, h4⟩ := h.statics (addrOf hrkOsFunctions, 8) (.tail _ (.tail _ (.tail _ (.head _))))
  ⟨h1, h2, h3, h4, hs⟩

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc T : Nat} {σ : RtState} {c P tb e : BitVec 64} {m : MachineData}
  {cst : List (BitVec 64 × List UInt8)}

omit [Host] in
private theorem succ_lt_word {x : Nat} (h : x < 2 ^ 64) (h1 : x ≠ 18446744073709551615) : x + 1 < 2 ^ 64 := by omega

/-- **The message and the abort.** -/
theorem message_ends (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k) (H : MessageHyps rt Sc tb e cst)
    (h : ClosurePre rt Sc σ c P T m) (hE : StderrEntry Sc σ c P tb m cst) : MessageEnds k rt Sc σ c P tb e m := by
  intro st ⟨hpc, hr, herr, σ1, R, hi⟩
  obtain ⟨ke, hke⟩ := H.eprint
  obtain ⟨kf, ks, ka, ki, hC⟩ := H.writer
  obtain ⟨kn, kg, kp, hU⟩ := H.number
  obtain ⟨S0, S1, Sa, h1, h2, h3, htls, Q, hW, hx⟩ := H.calls
  by_cases hid : WordAt st.data.dmem (addrOf counterLabel) 8 18446744073709551615
  · exact .done _ (.inr (.inr (.inr ⟨hpc, hid⟩)))
  have hcm : Mapped st.data.dmem (addrOf counterLabel) 8 := fun j hj ↦ by
    obtain ⟨g1, g2, -, g4⟩ := hE.statics (addrOf counterLabel, 8) (.tail _ (.tail _ (.head _)))
    exact (hi.mine (g1 j hj) (g4 _ (inRange_ofNat hj (Nat.lt_trans hj (by decide)))).1).1
  have hids : wordOf st.data.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64 :=
    succ_lt_word (lt_two64 (Nat.le_refl 8) (wordOf_lt_pow _ _ _)) fun hc ↦ hid ⟨hcm, hc⟩
  obtain ⟨hs, hM⟩ := site_of_run h hE hi.fr (fun _ hq ↦ hq) hi.df hr (Nat.le_refl Sc) fun _ ↦ hids
  exact (pool_message h1 h2 h3 hp hke hC hU htls H.plt hW (hx _ _ herr) hpc hs hM).mono fun _ h' ↦ h'.imp_right .inl

end

#guard_axioms message_ends

end ProverAsm.Runtime.X64.PoolInit
