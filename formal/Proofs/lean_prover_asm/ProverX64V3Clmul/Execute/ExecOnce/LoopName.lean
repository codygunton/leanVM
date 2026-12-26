module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopIns
public import ProverX64V3Clmul.Execute.ExecOnce.LoopRehash
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name (612 to 586)

`new_name`: a name the map does not hold. The map grown when it is full, the name found in the witness, its `Stream`
and its pops pushed, its index in the map; then its id is written (586) as for a name found. The other way out is an
allocation failure.

Hypotheses of the callees and of the loop: `StrRehashSpec`, `BcmpSpec`, `DfKept`, `GrowOneSpecForAlloc` (the two copies
of `grow_one`); `RhOk` (the pool `reserve_rehash` reads), `WitOk` (the witness's entries).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (GrowOneSpecForAlloc)
open ProverAsm.Runtime.X64.GrowOneRest (blockGrowOneSym)
open ProverAsm.Runtime.X64.GrowOneUsize (usizeGrowOneSym)

@[expose] public section

/-- **At 586, the new name's stream there**: the streams `ss`, the pops `ps` and the map with one more, the buffers
`h'` as they are now; the ghosts of the streams' state are `mixG g1 g'`. -/
def At586 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl0 : List Region)
    (M0 : DataMem → Prop) (e : BitVec 64) (s : String) (v : Nat) (ss : List StrE) (ps : List Nat)
    (tm : String → Option Nat) (we : Nat → BitVec 64 × Nat) (Xi : Region) (j : Nat) (st : MachineState) : Prop :=
  ∃ (h' : StrHdr) (en : StrE) (g' : Nat → BitVec 64), en.1 = s ∧ EntOk c we s en.2.1 en.2.2 ∧
    StrA c bl0 M0 h' (ss ++ [en]) (ps ++ [0]) (tmIns tm s ss.length) ∧
    StrG h' (ss ++ [en]).length (mixG g1 g') ∧
    PutG (mixG g1 g') e v ss.length j (h'.p.ptr, 8 * h'.p.cap.toNat) Xi g' ∧
    AtD k c D c586 (PAft c g0 (h'.blocks ++ bl0) (StrM c M0 h' (ss ++ [en]) (ps ++ [0]))) g' st

end

public section

variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64}
  {st : MachineState} {X : Region} {o : Nat} {e p : BitVec 64} {s : String} {v : Nat} {we : Nat → BitVec 64 × Nat}
  {Xi : Region} {j : Nat}

/-- **From 715**: the pops' word and the insert into the map. -/
theorem push_ins (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hlen : ps.length = ss.length)
    (h32 : ss.length + 1 < 2 ^ 32) (hmap : ∀ s w, tm s = some w ↔ ∃ hi : w < ss.length, ss[w].1 = s) (hs : tm s = none)
    (H : NmH c bl0 M0 X o e p s) (hXi : Xi ∈ bl0) (h72 : g1 72 = Xi.1) (h74 : g1 74 = BitVec.ofNat 64 j)
    (hj : 4 * j + 4 ≤ Xi.2) (hA : At715 k c D g0 g1 bl0 M0 e p s v ss ps tm we st) :
    Eventually (step1 Host.exe) (At586 k c D g0 g1 bl0 M0 e s v ss ps tm we Xi j) st := by
  obtain ⟨h, g, en, hen, hE, hO, hlt, hA⟩ := hA
  have hn : (ss ++ [en]).length = ss.length + 1 := by rw [List.length_append, List.length_singleton]
  have hnp : (ps ++ [0]).length = ss.length + 1 := by rw [List.length_append, List.length_singleton, hlen]
  have h32' : ps.length + 1 < 2 ^ 32 := hlen ▸ h32
  have hO2 := hO.pop hlt h32' (w := 0)
  refine (c715_step hp he hl hO hlt hA).bind fun st1 ⟨g, h141, h142, hA⟩ ↦ ?_
  refine (c718_step hp he hl hO hlt h32' h141 h142 hA).bind fun st2 h2 ↦ ?_
  refine Eventually.bind (p := fun st' ↦ ∃ g', SlotI h s g' ∧
    AtMid k c D c730 g0 g1 bl0 M0 e p s v h (ss ++ [en]) (ps ++ [0]) g' st')
    (h2.elim (fun ⟨g, hG, hA⟩ ↦ probe hp he hl hO2 h.t.mask 0 g st2 (Nat.le_add_left _ _) hG hA) fun h1 ↦ .done _ h1)
    fun st3 ⟨g, hG, hA⟩ ↦ ?_
  refine (c730_step hp he hl hO2 hG hA).bind fun st4 ⟨i0, g, hG, hA⟩ ↦ ?_
  refine (fix_slot hp he hl hO2 hn hG hA).bind fun st5 ⟨i, g, hG, hA⟩ ↦ ?_
  have hins := hG.ins
  refine (c744_step hp he hl hO2 hG hA).bind fun st6 ⟨g, hG, hN, hD, hA⟩ ↦ ?_
  refine (c745_step hp he hl hO2 hn hnp H hXi h72 h74 hj hG hN hD hA).mono fun st7 ⟨g, hS, hP, hA⟩ ↦ ?_
  exact ⟨h.ins i s p ss.length, en, g, hen, hE,
    ins_strA rfl hen rfl hO2 (hnp.trans hn.symm) hmap hs H.ok hins, hS, hP, hA⟩

/-- **A new name**, from the lookup's miss (612) to the write of its id (586), or an allocation failure. -/
theorem new_name (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hR : RhOk c M0) (hW : WitOk c M0 we)
    (hS : StrA c bl0 M0 h ss ps tm) (h32 : ss.length + 1 < 2 ^ 32) (hs : tm s = none) (H : NmH c bl0 M0 X o e p s)
    (hXi : Xi ∈ bl0) (h72 : g1 72 = Xi.1) (h74 : g1 74 = BitVec.ofNat 64 j) (hj : 4 * j + 4 ≤ Xi.2)
    (hA : AtNew k c D c612 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦ At586 k c D g0 g1 bl0 M0 e s v ss ps tm we Xi j st' ∨ AtAllocFailure st')
      st := by
  refine (c612_step hp he hl hrh hS hR hA).bind fun st1 h1 ↦ h1.elim (fun ⟨h', hG, hA⟩ ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  obtain ⟨-, -, hS', hroom⟩ := hG
  refine (srch hp he hl hbcmp hdk hS' H hW hA).bind fun st2 hA ↦ ?_
  refine (end_step hp he hl hgs hS' hroom hW hA).bind fun st3 h3 ↦ h3.elim (fun hA ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  refine (c697_step hp he hl hgp H h32 hA).bind fun st4 h4 ↦ h4.elim (fun hA ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  exact (push_ins hp he hl hS.ok.len h32 hS.ok.map hs H hXi h72 h74 hj hA).mono fun _ h1 ↦ .inl h1

#guard_axioms new_name

end

end ProverX64V3Clmul.Execute.ExecOnce
