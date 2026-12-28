module

public import ProverX64V3Clmul.Execute.ExecOnce.NmsModel
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the names of a part (595 to 800)

- `NmsH`: a part's names in their buffer, their bytes in areas of the entry;
- `NmsG`, `AtNms`: the loop's state after `i` names;
- `id_step`: a name's id written (586), to the next name or to the end;
- `name_step`: one name, found (`name_look`) or new (`new_name`);
- `names_loop`, `names_all`: all of them, from 595 to 800, or an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- **The names `nm`** in the buffer of `h`, name `i`'s bytes at `pn i`; `Mb` a fact kept by the blocks `B`. -/
structure NmsH (c : Call) (B : List Region) (Mb : DataMem → Prop) (h : PartHdr) (nm : List (String × Nat))
    (pn : Nat → BitVec 64) : Prop where
  blk : (h.names.ptr, 24 * h.names.cap.toNat) ∈ B
  le : nm.length ≤ h.names.cap.toNat
  lt : 24 * h.names.cap.toNat < 2 ^ 63
  held : HeldM c B Mb
  ref : ∀ i (hi : i < nm.length), ∀ d, Mb d → StrRefP d (h.names.ptr + BitVec.ofNat 64 (24 * i)) (pn i) nm[i].1 ∧
    WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16) 8 nm[i].2
  ok : ∀ i (hi : i < nm.length), NameOk c (pn i) nm[i].1
  res : ∀ i (hi : i < nm.length), 0 < nm[i].1.utf8ByteSize → Apart (pn i) nm[i].1.utf8ByteSize c.res 296
  vec : ∀ i (hi : i < nm.length), 0 < nm[i].1.utf8ByteSize → Apart (pn i) nm[i].1.utf8ByteSize c.vec 24

/-- **The ghosts after `i` names**, `g1` those at the part's start, `x` the ids' buffer. -/
structure NmsG (g1 : Nat → BitVec 64) (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (x : BitVec 64)
    (i : Nat) (g : Nat → BitVec 64) : Prop where
  hdr : PartG (mixG g1 g) h part g
  g72 : g 72 = x
  g74 : g 74 = BitVec.ofNat 64 i
  g120 : g 120 = h.names.ptr + BitVec.ofNat 64 (24 * part.1.length)

/-- **At the cut `A` after `i` names**: the streams' state, the ids written. -/
def AtNms [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (A : Cut2) (g0 g1 : Nat → BitVec 64) (B : List Region)
    (Mb : DataMem → Prop) (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (we : Nat → BitVec 64 × Nat)
    (wit : List (String × List (List LeanVM.Parameters.E))) (N0 : RSt) (x : BitVec 64) (i : Nat)
    (Q : (Nat → BitVec 64) → Prop) (st : MachineState) : Prop :=
  ∃ (H : StrHdr) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat) (ids : List Nat) (g : Nat → BitVec 64),
    StrA c ((x, 4 * part.1.length) :: B) (MIds Mb x ids) H ss ps tm ∧ EmpOk c H ss ∧
    NmsI c we wit part.1 N0 i ss ps tm ids ∧ StrG H ss.length g ∧ NmsG g1 h part x i g ∧ Q g ∧
    AtD k c D A (PAft c g0 (H.blocks ++ (x, 4 * part.1.length) :: B) (StrM c (MIds Mb x ids) H ss ps)) g st

/-- Name `i`'s entry at ghost 73. -/
def At73 (h : PartHdr) (i : Nat) (g : Nat → BitVec 64) : Prop := g 73 = h.names.ptr + BitVec.ofNat 64 (24 * i)

/-- After name `i`: the next one (595), or the names' end (789). -/
def NextNm [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (B : List Region)
    (Mb : DataMem → Prop) (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (we : Nat → BitVec 64 × Nat)
    (wit : List (String × List (List LeanVM.Parameters.E))) (N0 : RSt) (x : BitVec 64) (i : Nat)
    (st : MachineState) : Prop :=
  (i + 1 < part.1.length ∧ AtNms k c D nm82 g0 g1 B Mb h part we wit N0 x (i + 1) (At73 h (i + 1)) st) ∨
    (i + 1 = part.1.length ∧ AtNms k c D c789 g0 g1 B Mb h part we wit N0 x (i + 1) (fun _ ↦ True) st)

end

public section

theorem mixG_off {g1 g : Nat → BitVec 64} {j : Nat} (h : j < 56 ∨ 65 < j) : mixG g1 g j = g1 j :=
  ite_eq_right (by omega)

theorem mixG_on {g1 g : Nat → BitVec 64} {j : Nat} (h : 56 ≤ j) (h' : j ≤ 65) : mixG g1 g j = g j :=
  ite_eq_left ⟨h, h'⟩

/-- The part's ghosts after a name: the streams' may change. -/
theorem NmsG.next {g1 g g' : Nat → BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    {x : BitVec 64} {i : Nat} (hG : NmsG g1 h part x i g)
    (hk : ∀ q < 91, q < 56 ∨ 65 < q → q ≠ 73 → q ≠ 74 → g' q = g q) (h74 : g' 74 = BitVec.ofNat 64 (i + 1))
    (h120 : g' 120 = g 120) : NmsG g1 h part x (i + 1) g' where
  hdr :=
    { keep := fun j hj hj' ↦ by
        by_cases hc : 56 ≤ j ∧ j ≤ 65
        · exact (mixG_on hc.1 hc.2).symm
        · have hc' : j < 56 ∨ 65 < j := by omega
          rw [mixG_off hc', hk j (by omega) hc' (by omega) (by omega), hG.hdr.keep j hj hj', mixG_off hc']
      prnt := by
        rw [mixG_off (.inr (by decide)), hk 67 (by decide) (.inr (by decide)) (by decide) (by decide), hG.hdr.prnt,
          mixG_off (.inr (by decide))]
      nLen := (hk 85 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.hdr.nLen
      nPtr := (hk 86 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.hdr.nPtr
      iCap := (hk 87 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.hdr.iCap
      iPtr := (hk 88 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.hdr.iPtr
      iLen := (hk 89 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.hdr.iLen }
  g72 := (hk 72 (by decide) (.inr (by decide)) (by decide) (by decide)).trans hG.g72
  g74 := h74
  g120 := h120.trans hG.g120

/-- Entry `i + 1` is the end for the last name only. -/
theorem name_end {p : BitVec 64} {i n : Nat} (hi : i < n) (hn : 24 * n < 2 ^ 64) :
    p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = p + BitVec.ofNat 64 (24 * n) ↔ i + 1 = n := by
  rw [addr_add]
  constructor
  · intro h
    have := ofNat_eq (show 24 * i + 24 < 2 ^ 64 by omega) hn ((BitVec.add_right_inj p).mp h)
    omega
  · rintro rfl
    rfl

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {B R : List Region} {Mb Mr : DataMem → Prop}
  {g0 g1 g gb : Nat → BitVec 64} {st : MachineState} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
  {we : Nat → BitVec 64 × Nat} {N0 : RSt}
  {wit : List (String × List (List LeanVM.Parameters.E))} {x : BitVec 64} {i w : Nat} {pn : Nat → BitVec 64}
  {H : StrHdr} {ss : List StrE} {ps ids : List Nat} {tm : String → Option Nat}

omit [Host] in
/-- Name `i` as the lookup asks for it. -/
theorem NmsH.nm (hN : NmsH c B Mb h part.1 pn) (hi : i < part.1.length) (hids : ids.length ≤ part.1.length) :
    NmH c ((x, 4 * part.1.length) :: B) (MIds Mb x ids) (h.names.ptr, 24 * h.names.cap.toNat) (24 * i)
      (h.names.ptr + BitVec.ofNat 64 (24 * i)) (pn i) part.1[i].1 where
  blk := List.mem_cons_of_mem _ hN.blk
  off := rfl
  le := by
    have := hN.le
    show 24 * i + 24 ≤ 24 * h.names.cap.toNat
    omega
  held := mids_held hN.held hids
  ref := fun d hd ↦ (hN.ref i hi d hd.1).1
  lt := (hN.ok i hi).2.1
  area := (hN.ok i hi).2.2.1
  prog := (hN.ok i hi).2.2.2
  res := hN.res i hi
  vec := hN.vec i hi

/-- **586's step in the loop**: the id `w` of name `i` written; `gb` the ghosts of the streams' state there. -/
theorem id_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hN : NmsH c B Mb h part.1 pn)
    (hi : i < part.1.length) (hS : StrA c ((x, 4 * part.1.length) :: B) (MIds Mb x ids) H ss ps tm)
    (hE : EmpOk c H ss) (hlen : ids.length = i) (hG : StrG H ss.length gb) (h72 : gb 72 = x)
    (h74 : gb 74 = BitVec.ofNat 64 i) (h120 : gb 120 = h.names.ptr + BitVec.ofNat 64 (24 * part.1.length))
    (hw : w < ss.length) (hwp : w < ps.length) (hsum : part.1[i].2 + ps[w] < 2 ^ 64)
    (hI : NmsI c we wit part.1 N0 (i + 1) ss (ps.set w (part.1[i].2 + ps[w])) tm (ids ++ [w]))
    (hNG : ∀ g', (∀ q < 91, q ≠ 73 → q ≠ 74 → g' q = gb q) → g' 74 = BitVec.ofNat 64 (i + 1) → g' 120 = gb 120 →
      NmsG g1 h part x (i + 1) g')
    (hP : PutG gb (h.names.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].2 w i (H.p.ptr, 8 * H.p.cap.toNat)
      (x, 4 * part.1.length) g)
    (hA : AtD k c D c586
      (PAft c g0 (H.blocks ++ (x, 4 * part.1.length) :: B) (StrM c (MIds Mb x ids) H ss ps)) g st) :
    Eventually (step1 Host.exe) (NextNm k c D g0 g1 B Mb h part we wit N0 x i) st := by
  obtain ⟨σ', hrt⟩ := hA.p.rt
  have hXi : (x, 4 * part.1.length) ∈ (x, 4 * part.1.length) :: B := List.mem_cons_self
  have hXb : (x, 4 * part.1.length) ∈ H.blocks ++ (x, 4 * part.1.length) :: B := List.mem_append_right _ hXi
  have hj : 4 * i + 4 ≤ 4 * part.1.length := by omega
  have hcap := hN.le
  have hclt := hN.lt
  have hnd := (List.nodup_cons.mp (List.nodup_append.mp hS.nd).2.1).1
  have hW := hS.hitW he hrt hXi (j := i) (v := part.1[i].2) hj hw hsum (M1 := MIds Mb x (ids ++ [w]))
    fun d d' hd hs hword ↦ by
      subst hlen
      exact mids_snoc hN.held hi (hrt.handed _ hXb).2.1
        (fun a ha ↦ off_block he hrt hXb (bl' := B) (fun Y hY ↦ ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hY),
          fun e ↦ hnd (e ▸ hY)⟩) ha) hd hs hword
  have H' : NmH c (H.blocks ++ (x, 4 * part.1.length) :: B) (StrM c (MIds Mb x ids) H ss ps) _ _ _ _ _ :=
    (hN.nm (x := x) (ids := ids) hi (by omega)).mono (fun _ hx ↦ List.mem_append_right _ hx) hS.heldM fun _ hd ↦ hd.1
  have hend := name_end (p := h.names.ptr) hi (show 24 * part.1.length < 2 ^ 64 by omega)
  have hS2 := hS.count (M1 := MIds Mb x (ids ++ [w])) (mids_held hN.held (by
    rw [List.length_append, List.length_singleton]
    omega)) w (part.1[i].2 + ps[w])
  refine (c586_step hp he hl H' (hS.hit hG hXi h72 h74 hj (Nat.lt_of_le_of_lt (Nat.zero_le _) hw)) hw hW
    (fun hne ↦ ?_) hP hA).mono fun st1 h1 ↦ ?_
  · rw [h120] at hne
    have h1 : i + 1 ≠ part.1.length := fun e ↦ hne (hend.mpr e)
    show 24 * i + 48 ≤ 24 * h.names.cap.toNat
    omega
  · rw [h120] at h1
    rcases h1 with ⟨hq, g', hx, hB⟩ | ⟨hq, g', hx, h73, hB⟩
    · have hNG' := hNG g' (fun q hq h1 h2 ↦ hx.keep q hq h1 h2) hx.len hx.fin
      exact .inr ⟨hend.mp hq, H, ss, _, tm, _, g', hS2, hE, hI,
        hG.of fun q _ hq ↦ hx.keep q (by omega) (by omega) (by omega), hNG', trivial, hB⟩
    · have hNG' := hNG g' (fun q hq h1 h2 ↦ hx.keep q hq h1 h2) hx.len hx.fin
      have hne : i + 1 ≠ part.1.length := fun e ↦ hq (hend.mpr e)
      exact .inl ⟨by omega, H, ss, _, tm, _, g', hS2, hE, hI,
        hG.of fun q _ hq ↦ hx.keep q (by omega) (by omega) (by omega), hNG', by
          unfold At73
          rw [h73, addr_add]
          exact congrArg (fun y ↦ h.names.ptr + BitVec.ofNat 64 y) (Nat.mul_succ 24 i).symm, hB⟩

/-- **One name**: found, or new. -/
theorem name_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hR : RhOk c Mb) (hW : WitOk c Mb we)
    (hN : NmsH c B Mb h part.1 pn) (hi : i < part.1.length)
    (hA : AtNms k c D nm82 g0 g1 B Mb h part we wit N0 x i (At73 h i) st) :
    Eventually (step1 Host.exe) (fun st' ↦ NextNm k c D g0 g1 B Mb h part we wit N0 x i st' ∨ AtAllocFailure st')
      st := by
  obtain ⟨H, ss, ps, tm, ids, g, hS, hE, hI, hG, hNG, h73, hA⟩ := hA
  have hXi : (x, 4 * part.1.length) ∈ (x, 4 * part.1.length) :: B := List.mem_cons_self
  have hj : 4 * i + 4 ≤ 4 * part.1.length := by omega
  have hNm := hN.nm (x := x) (ids := ids) hi (by have := hI.len; omega)
  have hcnt := hI.cnt
  have hsum := hI.sum
  rw [left_sum hi] at hsum
  refine (name_look hp he hl hbcmp hdk hS hE hNm (fun d hd ↦ (hN.ref i hi d hd.1).2) hG h73 hXi hNG.g72 hNG.g74 hj
    hA hA.p).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hs, g2, hN2, hA2⟩ | ⟨w, hw, g2, hP, hA2⟩
  · -- a new name
    refine (new_name hp he hl hrh hbcmp hdk hgs hgp (hR.mono fun _ hd ↦ hd.1) (hW.mono fun _ hd ↦ hd.1) hS (by omega) hs
      hNm hXi hNG.g72 hNG.g74 hj ⟨hN2.new, hG.of fun q _ hq ↦ hN2.gh.keep q (by omega), hA2⟩).bind fun st2 h2 ↦
        h2.elim (fun h2 ↦ ?_) fun h2 ↦ .done _ (.inr h2)
    obtain ⟨H', en, g3, hen, hEn, hS3, hG3, hP3, hA3⟩ := h2
    have hlp : ps.length = ss.length := hS.ok.len
    have hwl : ss.length < (ss ++ [en]).length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _
    have hwp : ss.length < (ps ++ [0]).length := by
      rw [List.length_append, List.length_singleton, hlp]
      exact Nat.lt_succ_self _
    have h0 := get_last0 hlp hwp
    have hset : (ps ++ [0]).set ss.length (part.1[i].2 + (ps ++ [0])[ss.length]) = ps ++ [part.1[i].2] := by
      rw [h0, Nat.add_zero, ← hlp]
      exact set_last0 _ _
    have hoff : ∀ q, q < 56 ∨ 65 < q → mixG g g3 q = g q := fun q ↦ mixG_off
    refine (id_step hp he hl hN hi hS3 (EmpOk.of_some hS3.ok (s := part.1[i].1) (w := ss.length) (ite_eq_left rfl))
      hI.len hG3 ((hoff 72 (.inr (by decide))).trans hNG.g72) ((hoff 74 (.inr (by decide))).trans hNG.g74)
      ((hoff 120 (.inr (by decide))).trans hNG.g120) hwl hwp (by rw [h0]; omega)
      (by rw [hset]; exact hI.push hi hS.ok.map hs hlp hen hEn)
      (fun g' hk h74 h120 ↦ hNG.next (fun q hq hq' h1 h2 ↦ (hk q hq h1 h2).trans (hoff q hq')) h74
        (h120.trans (hoff 120 (.inr (by decide))))) hP3 hA3).mono fun _ h ↦ .inl h
  · -- found
    obtain ⟨hwl, -⟩ := (hS.ok.map _ _).mp hw
    have hwp : w < ps.length := by
      rw [hS.ok.len]
      exact hwl
    have := get_le_sum ps w hwp
    exact (id_step hp he hl hN hi hS hE hI.len hG hNG.g72 hNG.g74 hNG.g120 hwl hwp (by omega)
      (hI.hit hi hS.ok.map hw hwp) (fun g' hk h74 h120 ↦ hNG.next (fun q hq _ h1 h2 ↦ hk q hq h1 h2) h74 h120)
      hP hA2).mono fun _ h ↦ .inl h

/-- **The names from `i` on**, to 789. -/
theorem names_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hR : RhOk c Mb) (hW : WitOk c Mb we)
    (hN : NmsH c B Mb h part.1 pn) : ∀ (r i : Nat) (st : MachineState), i < part.1.length → part.1.length ≤ i + r →
      AtNms k c D nm82 g0 g1 B Mb h part we wit N0 x i (At73 h i) st →
      Eventually (step1 Host.exe) (fun st' ↦
        AtNms k c D c789 g0 g1 B Mb h part we wit N0 x part.1.length (fun _ ↦ True) st' ∨ AtAllocFailure st') st := by
  intro r
  induction r with
  | zero => exact fun i st h1 h2 _ ↦ absurd h1 (by omega)
  | succ r ih =>
    exact fun i st h1 h2 hA ↦ (name_step hp he hl hrh hbcmp hdk hgs hgp hR hW hN h1 hA).bind fun st1 h3 ↦ h3.elim
      (fun h3 ↦ h3.elim (fun ⟨h4, hA'⟩ ↦ ih (i + 1) st1 h4 (by omega) hA') fun ⟨h4, hA'⟩ ↦ .done _ (.inl (h4 ▸ hA')))
      fun h3 ↦ .done _ (.inr h3)

/-- **The names of a part**, from 595 to its ids (800), or an allocation failure. `R` are the function's blocks but the
streams' buffers `H`, the names' and the ids'; `Mr` is what is left of `Mb` without the names' buffer. -/
theorem names_all (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (hfree : FreeSpec c.rt c.S) (hR : RhOk c Mb)
    (hW : WitOk c Mb we) (hN : NmsH c (h.names.block 24 ++ R) Mb h part.1 pn) (hMr : HeldM c R Mr)
    (hbr : ∀ d, Mb d → Mr d) (hS : StrA c (h.names.block 24 ++ R) Mb H ss ps tm) (hE : EmpOk c H ss)
    (hent : ∀ en ∈ ss, EntOk c we en.1 en.2.1 en.2.2) (hcnt : ss.length + part.1.length < 2 ^ 32)
    (hsum : ps.sum + (part.1.map (·.2)).sum < 2 ^ 64) (hG : StrG H ss.length g1) (h71 : g1 71 = h.names.cap)
    {strs : List ProverAsm.Model.Execute.Stream}
    (hA : AtD k c D nm82 (PNm c g0 g1 (H.blocks ++ (h.names.block 24 ++ R)) (StrM c Mb H ss ps) h part 0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ (H' : StrHdr) (ss' : List StrE) (ps' : List Nat) (tm' : String → Option Nat) (ids : List Nat)
        (g' : Nat → BitVec 64), StrA c ((g 72, 4 * part.1.length) :: R) (MIds Mr (g 72) ids) H' ss' ps' tm' ∧
        EmpOk c H' ss' ∧ NmsI c we wit part.1 (ss.map (·.1), strs, ps, []) part.1.length ss' ps' tm' ids ∧
        StrG H' ss'.length g' ∧ g' 72 = g 72 ∧
        AtD k c D c800 (PIds c g0 (mixG g1 g') (H'.blocks ++ R) (StrM c (MIds Mr (g 72) ids) H' ss' ps') h part)
          g' st') ∨ AtAllocFailure st') st := by
  have hP : PNm c g0 g1 (H.blocks ++ (h.names.block 24 ++ R)) (StrM c Mb H ss ps) h part 0 g st.data := hA.p
  have hpos : part.1.length ≠ 0 := by have := hP.lt; omega
  have hid := hsBlk_pos hpos
  have hold : ∀ j < 72, j ≠ 67 → g j = g1 j := hP.hdr.keep
  -- the state before the first name
  have hS0 : StrA c ((g 72, 4 * part.1.length) :: (h.names.block 24 ++ R)) (MIds Mb (g 72) []) H ss ps tm :=
    ⟨hS.ok, List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hP.new, hS.nd⟩), mids_held hS.held (Nat.zero_le _)⟩
  have hmix : ∀ j < 72, j ≠ 67 → mixG g1 g j = g1 j := fun j hj hj' ↦ by
    by_cases hc : 56 ≤ j ∧ j ≤ 65
    · exact (mixG_on hc.1 hc.2).trans (hold j hj hj')
    · exact mixG_off (by omega)
  have hA0 : AtNms k c D nm82 g0 g1 (h.names.block 24 ++ R) Mb h part we wit
      (ss.map (·.1), strs, ps, []) (g 72) 0 (At73 h 0) st :=
    ⟨H, ss, ps, tm, [], g, hS0, hE,
      { mod := ⟨strs, rfl⟩
        len := rfl
        gid := fun q hq ↦ absurd hq (Nat.not_lt_zero _)
        ent := hent
        cnt := hcnt
        sum := hsum },
      hG.of fun q _ hq ↦ hold q (by omega) (by omega),
      { hdr := hP.hdr.base (fun j hj hj' ↦ (hold j hj hj').trans (hmix j hj hj').symm) (mixG_off (.inr (by decide)))
        g72 := rfl
        g74 := hP.idx
        g120 := hP.fin }, hP.name,
      { hA with
        p :=
          { df := hP.df
            ghosts := hP.ghosts
            rt := by
              obtain ⟨σ', hrt⟩ := hP.rt
              refine ⟨σ', rtNow_mem hrt fun b ↦ ?_⟩
              rw [hid]
              exact List.perm_middle.mem_iff
            mem := ⟨⟨hP.mem.1, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩, hP.mem.2⟩ } }⟩
  refine (names_loop hp he hl hrh hbcmp hdk hgs hgp hR hW hN part.1.length 0 st hP.lt (Nat.le_add_left _ _) hA0).bind
    fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  obtain ⟨H', ss', ps', tm', ids, g2, hS2, hE2, hI2, hG2, hNG, -, hB⟩ := h1
  have hQ : PAft c g0 (H'.blocks ++ (g 72, 4 * part.1.length) :: (h.names.block 24 ++ R))
    (StrM c (MIds Mb (g 72) ids) H' ss' ps') g2 st1.data := hB.p
  have hperm : (H'.blocks ++ (g 72, 4 * part.1.length) :: (h.names.block 24 ++ R)).Perm
      (h.names.block 24 ++ (hsBlk part.1.length (g2 72) ++ (H'.blocks ++ R))) := by
    rw [hid, hNG.g72]
    refine List.perm_iff_count.mpr fun a ↦ ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hnd := hperm.nodup_iff.mp hS2.nd
  have hS3 : StrA c ((g 72, 4 * part.1.length) :: R) (MIds Mr (g 72) ids) H' ss' ps' tm' :=
    ⟨hS2.ok, hS2.nd.sublist (((List.sublist_append_right _ _).cons_cons _).append_left _),
      mids_held hMr (Nat.le_of_eq hI2.len)⟩
  have hsub : ∀ Y ∈ H'.blocks ++ (g 72, 4 * part.1.length) :: R,
      Y ∈ hsBlk part.1.length (g2 72) ++ (H'.blocks ++ R) := fun Y hY ↦ by
    rw [hid, hNG.g72]
    exact (List.perm_middle (a := (g 72, 4 * part.1.length)) (l₁ := H'.blocks) (l₂ := R)).mem_iff.mp hY
  refine (c789_step hp he hl hfree hNG.hdr ((mixG_off (.inr (by decide))).trans h71) hNG.g74 hpos
    (fun b hb hb' ↦ (List.nodup_append.mp hnd).2.2 b hb b hb' rfl)
    (hS2.heldM.mono fun _ hY ↦ hperm.mem_iff.mp hY) (hS3.heldM.mono hsub)
    (fun d hd ↦ ⟨⟨hbr d hd.1.1, hd.1.2⟩, hd.2⟩) hB
    { df := hQ.df
      ghosts := hQ.ghosts
      rt := by
        obtain ⟨σ', hrt⟩ := hQ.rt
        exact ⟨σ', rtNow_mem hrt fun b ↦ hperm.symm.mem_iff⟩
      mem := hQ.mem }).mono fun st2 ⟨g', hk, hC⟩ ↦ .inl ⟨H', ss', ps', tm', ids, g', hS3, hE2, hI2, ?_⟩
  have hg : ∀ j, 56 ≤ j → j ≤ 65 → g' j = g2 j := fun j _ _ ↦ hk j
  have hmx : mixG g1 g' = mixG g1 g2 := funext fun j ↦ by
    by_cases hc : 56 ≤ j ∧ j ≤ 65
    · rw [mixG_on hc.1 hc.2, mixG_on hc.1 hc.2, hg j hc.1 hc.2]
    · rw [mixG_off (by omega), mixG_off (by omega)]
  exact ⟨hG2.of hg, (hk 72).trans hNG.g72, by rw [hmx]; exact hC⟩

#guard_axioms name_step
#guard_axioms names_all

end

end ProverX64V3Clmul.Execute.ExecOnce
