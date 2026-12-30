module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopHit
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the whole lookup in `stream_of` (525 to 586 or 612)

- `Looked`: the lookup's end: the name in the map, at 586 with its id, or not in it, at 612;
- `match_loop`: a group's matches, by the number `m` of their bits, which gets smaller;
- `lookup`: the groups, as many as the table has buckets at most (`Seen.lt`, for a table without a `DELETED` byte).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (NoDeleted)

@[expose] public section

/-- **The lookup's end.** -/
def Looked [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl : List Region)
    (M : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (tm : String → Option Nat) (Xp Xi : Region) (j : Nat) (st' : MachineState) :
    Prop :=
  (tm s = none ∧ ∃ n g', ProbeG g1 e p s v ctrl t n g' ∧ AtD k c D c612 (PAft c g0 bl M) g' st') ∨
  ∃ w, tm s = some w ∧ ∃ n g', HitG g1 e p s v ctrl t n w j Xp Xi g' ∧ AtD k c D c586 (PAft c g0 bl M) g' st'

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g1 : Nat → BitVec 64} {X Xp Xi : Region} {o : Nat} {e p ctrl : BitVec 64} {s : String} {v n np j : Nat}
  {t : HashTable.RawTable String Nat} {tm : String → Option Nat}

/-- **A group's matches** (537): the lookup's end, or the next group (525). -/
theorem match_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (H : NmH c bl M X o e p s) (hT : TabIn bl M ctrl t tm) (hE : TabEnt M ctrl t) (hS : Seen t s n)
    (hH : HitH bl g1 tm Xp Xi np j) :
    ∀ (m : Nat) (g : Nat → BitVec 64) (st : MachineState), Left t s n m → MatchG g1 e p s v ctrl t n m g →
      AtD k c D b537 (PAft c g0 bl M) g st →
      Eventually (step1 Host.exe) (fun st' ↦ Looked k c D g0 g1 bl M e p s v ctrl t tm Xp Xi j st' ∨
        (Seen t s (n + 1) ∧ ∃ g', ProbeG g1 e p s v ctrl t (n + 1) g' ∧
          AtD k c D p525 (PAft c g0 bl M) g' st')) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hL hG hA
    -- past a match that is another name
    have past : ∀ st1, AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st1 →
        Eventually (step1 Host.exe) (fun st' ↦ Looked k c D g0 g1 bl M e p s v ctrl t tm Xp Xi j st' ∨
          (Seen t s (n + 1) ∧ ∃ g', ProbeG g1 e p s v ctrl t (n + 1) g' ∧
            AtD k c D p525 (PAft c g0 bl M) g' st')) st1 := fun st1 h ↦ by
      rcases h with ⟨hn, g', hG', hA'⟩ | h | ⟨m', g', hlt, hL', hG', hA'⟩
      · exact .done _ (.inl (.inl ⟨hn, n, g', hG', hA'⟩))
      · exact .done _ (.inr h)
      · exact ih m' hlt g' st1 hL' hG' hA'
    exact (b537_step hp he hl H.held hT hG hA).bind fun st1 ⟨b, g', hG1, hA1⟩ ↦
      (c543_step hp he hl hbcmp hdk H hT hE hS hL hG1 hA1).bind fun st2 h ↦ h.elim (past st2)
        fun ⟨g2, hG2, hiff, hA2⟩ ↦ (c551_step hp he hl H.held hT hE hS hL hG2 hiff hH hA2).bind fun st3 h ↦
          h.elim (past st3) fun ⟨w, g3, hw, hG3, hA3⟩ ↦ .done _ (.inl (.inr ⟨w, hw, n, g3, hG3, hA3⟩))

/-- **The lookup** from group `n`, `r` groups left at most. -/
theorem lookup_from (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (H : NmH c bl M X o e p s) (hT : TabIn bl M ctrl t tm) (hE : TabEnt M ctrl t) (hnd : NoDeleted t)
    (hH : HitH bl g1 tm Xp Xi np j) :
    ∀ (r n : Nat) (g : Nat → BitVec 64) (st : MachineState), t.mask + 1 ≤ n + r → Seen t s n →
      ProbeG g1 e p s v ctrl t n g → AtD k c D p525 (PAft c g0 bl M) g st →
      Eventually (step1 Host.exe) (Looked k c D g0 g1 bl M e p s v ctrl t tm Xp Xi j) st := by
  intro r
  induction r with
  | zero =>
    intro n g st hr hS _ _
    have := hS.lt hT.rep (exists_empty hT.rep hnd)
    omega
  | succ r ih =>
    intro n g st hr hS hG hA
    exact (p525_step hp he hl H.held hT hG hS hA).bind fun st1 h ↦ by
      rcases h with ⟨hn, g', hG', hA'⟩ | ⟨hS', g', hG', hA'⟩ | ⟨m, g', hL, hG', hA'⟩
      · exact .done _ (.inl ⟨hn, n, g', hG', hA'⟩)
      · exact ih (n + 1) g' st1 (by omega) hS' hG' hA'
      · exact (match_loop hp he hl hbcmp hdk H hT hE hS hH m g' st1 hL hG' hA').bind fun st2 h ↦ h.elim (.done _)
          fun ⟨hS2, g2, hG2, hA2⟩ ↦ ih (n + 1) g2 st2 (by omega) hS2 hG2 hA2

/-- **A name looked up**, from its bytes' hash (670), for a table with a block. -/
theorem lookup (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (H : NmH c bl M X o e p s) (hT : TabIn bl M ctrl t tm) (hE : TabEnt M ctrl t) (hnd : NoDeleted t)
    (hH : HitH bl g1 tm Xp Xi np j) (h62 : g1 62 = ctrl) (h63 : g1 63 = BitVec.ofNat 64 t.mask)
    (hv : ∀ d, M d → WordAt d (e + BitVec.ofNat 64 16) 8 v) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtD k c D h670 (P670 c g0 g1 bl M e p s) g st) :
    Eventually (step1 Host.exe) (Looked k c D g0 g1 bl M e p s v ctrl t tm Xp Xi j) st :=
  (h670_step hp he hl H hT h62 h63 hv hA).bind fun st1 ⟨g', hG, hA'⟩ ↦
    lookup_from hp he hl hbcmp hdk H hT hE hnd hH (t.mask + 1) 0 g' st1 (by omega) (Seen.zero t s) hG hA'

#guard_axioms lookup

end

end ProverX64V3Clmul.Execute.ExecOnce
