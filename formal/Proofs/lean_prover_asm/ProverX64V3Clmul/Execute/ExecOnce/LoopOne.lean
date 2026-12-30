module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopStr
public import ProverX64V3Clmul.Execute.ExecOnce.LoopNames
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): one name of a part on the streams' state (595 to 586 or 612, and 586's writes)

- `EmpOk`: the table has a block once there is a stream; before, its static group is off the result and the `Vec`;
- `name_look`: a name hashed and looked up, whichever the table: found (586), or not in the map (612);
- `off_block`: a held byte of other blocks, or of an area, is not in a block of the function's;
- `StrA.hitW`, `StrA.count`: the two writes of 586 keep the streams' state, with stream `w`'s pops `v` more.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The table before its first insert, and after it.** -/
structure EmpOk (c : Call) (h : StrHdr) (ss : List StrE) : Prop where
  pos : h.t.mask ≠ 0 → 0 < ss.length
  res : h.t.mask = 0 → Apart h.ctrl 16 c.res 296
  vec : h.t.mask = 0 → Apart h.ctrl 16 c.vec 24

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl bl0 : List Region} {M0 M1 : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {h : StrHdr} {ss : List StrE} {ps : List Nat}
  {tm : String → Option Nat}

/-- With a name in the map, the table has a block. -/
theorem EmpOk.of_some (hO : StrOk c h ss ps tm) {s : String} {w : Nat} (hs : tm s = some w) : EmpOk c h ss := by
  obtain ⟨n, -, j, -, hf, -⟩ := hO.rep.reach s w hs
  have h0 := full_mask hO.rep Nat.and_le_right hf
  obtain ⟨hi, -⟩ := (hO.map s w).mp hs
  exact ⟨fun _ ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) hi, fun h ↦ absurd h h0, fun h ↦ absurd h h0⟩

/-- **A name hashed and looked up** (595): its stream `w`, at 586, or none, at 612. -/
theorem name_look (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hS : StrA c bl0 M0 h ss ps tm) (hE : EmpOk c h ss) {X Xi : Region} {o : Nat} {e p : BitVec 64} {s : String}
    {v j : Nat} (H : NmH c bl0 M0 X o e p s) (hv : ∀ d, M0 d → WordAt d (e + BitVec.ofNat 64 16) 8 v)
    (hG : StrG h ss.length g) (h73 : g 73 = e) (hXi : Xi ∈ bl0) (h72 : g 72 = Xi.1)
    (h74 : g 74 = BitVec.ofNat 64 j) (hj : 4 * j + 4 ≤ Xi.2) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtD k c D nm82 P g st) (hP : PAft c g0 (h.blocks ++ bl0) (StrM c M0 h ss ps) g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (tm s = none ∧ ∃ g', NamG g e p s v g' ∧
        AtD k c D c612 (PAft c g0 (h.blocks ++ bl0) (StrM c M0 h ss ps)) g' st') ∨
      ∃ w, tm s = some w ∧ ∃ g', PutG g e v w j (h.p.ptr, 8 * h.p.cap.toNat) Xi g' ∧
        AtD k c D c586 (PAft c g0 (h.blocks ++ bl0) (StrM c M0 h ss ps)) g' st') st := by
  have H' : NmH c (h.blocks ++ bl0) (StrM c M0 h ss ps) X o e p s :=
    H.mono (fun _ hx ↦ List.mem_append_right _ hx) hS.heldM fun _ hd ↦ hd.1
  have hv' : ∀ d, StrM c M0 h ss ps d → WordAt d (e + BitVec.ofNat 64 16) 8 v := fun d hd ↦ hv d hd.1
  refine (name_hash hp he hl H' h73 hA hP).bind fun st1 ⟨g1, h1⟩ ↦ ?_
  by_cases h0 : h.t.mask = 0
  · have hT : TabE c (StrM c M0 h ss ps) h.ctrl h.t tm :=
      { rep := hS.ok.rep
        mask := h0
        area := (hS.ok.stat h0).1
        res := hE.res h0
        vec := hE.vec h0
        bytes := fun d hd j hj ↦ hd.2.tab.bytes j (by unfold HashTable.ctrlLen; omega) }
    exact (lookup_empty hp he H' hT hG.g62 hG.g63 hv' h1).mono fun st2 h2 ↦ .inl h2
  · exact (lookup hp he hl hbcmp hdk H' (hS.tab h0) hS.ent hS.ok.noDel (hS.hit hG hXi h72 h74 hj (hE.pos h0))
      hG.g62 hG.g63 hv' h1).mono fun st2 h2 ↦ h2.elim
        (fun ⟨hn, _, g', hG', hA'⟩ ↦ .inl ⟨hn, g', hG'.nam, hA'⟩)
        fun ⟨w, hw, _, g', hG', hA'⟩ ↦ .inr ⟨w, hw, g', hG'.put, hA'⟩

/-- **A held byte of other blocks**, or of an area, is not in the block `X`. -/
theorem off_block (he : Entry c) {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d) {X : Region} (hX : X ∈ bl)
    {bl' : List Region} (hb : ∀ Y ∈ bl', Y ∈ bl ∧ Y ≠ X) {a : BitVec 64} (ha : Held c bl' a) :
    ¬ InRange X.1 X.2 a := fun hin ↦ by
  rcases ha with ⟨Y, hY, h⟩ | ⟨b, n, har, h⟩
  · obtain ⟨hYm, hne⟩ := hb Y hY
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
    exact Apart.not_inRange (rtNow_apart hrt hYm hX hne) (hrt.handed Y hYm).2.1 (hrt.handed X hX).2.1 hi hin
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
    obtain ⟨j, hj, e⟩ := SegRun.inRange_addr hin
    exact Fr.heapish_not_clean (hrt.heapish hX j hj) (he.ok.clean_of_area har) hi e.symm

omit [Host] in
/-- A range of a block is in it. -/
theorem in_block {x a : BitVec 64} {o n N : Nat} (hle : o + n ≤ N) (h : InRange (x + BitVec.ofNat 64 o) n a) :
    InRange x N a := by
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
  rw [addr_add]
  exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)

/-- **586's two writes on the streams' state**: `M1` what `M0` becomes with the id `w` written at slot `j`. -/
theorem StrA.hitW (hS : StrA c bl0 M0 h ss ps tm) (he : Entry c) {σ' : RtState} {d0 : MachineData}
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d0) {Xi : Region} (hXi : Xi ∈ bl0) {j v w : Nat} (hj : 4 * j + 4 ≤ Xi.2)
    (hw : w < ss.length) (hsum : v + ps[w]'(by rw [hS.ok.len]; exact hw) < 2 ^ 64)
    (hM1 : ∀ d d', M0 d → (∀ a, Held c bl0 a → ¬ InRange (Xi.1 + BitVec.ofNat 64 (4 * j)) 4 a →
      d'.get? a = d.get? a) → WordAt d' (Xi.1 + BitVec.ofNat 64 (4 * j)) 4 w → M1 d') :
    HitW c (h.blocks ++ bl0) (StrM c M0 h ss ps)
      (StrM c M1 h ss (ps.set w (v + ps[w]'(by rw [hS.ok.len]; exact hw))))
      (h.p.ptr, 8 * h.p.cap.toNat) Xi w j v (ps[w]'(by rw [hS.ok.len]; exact hw)) := by
  have hwp : w < ps.length := by
    rw [hS.ok.len]
    exact hw
  have hpLe := hS.ok.pLe
  have hbp : h.p.block 8 = [(h.p.ptr, 8 * h.p.cap.toNat)] :=
    vec_block (n := ss.length) (by omega) hpLe
  have hPm : (h.p.ptr, 8 * h.p.cap.toNat) ∈ h.p.block 8 := by
    rw [hbp]
    exact List.mem_singleton_self _
  have hPb : (h.p.ptr, 8 * h.p.cap.toNat) ∈ h.blocks ++ bl0 := mem_p hPm
  have hXb : Xi ∈ h.blocks ++ bl0 := List.mem_append_right _ hXi
  have hnw : NoWrap h.p.ptr (8 * h.p.cap.toNat) := (hrt.handed _ hPb).2.1
  -- the blocks are distinct
  have nd1 := List.nodup_append.mp hS.nd
  have nd2 := List.nodup_append.mp nd1.1
  have nd3 := List.nodup_append.mp nd2.2.1
  have sP : ∀ Y ∈ h.s.block 40, Y ∈ h.blocks ++ bl0 ∧ Y ≠ (h.p.ptr, 8 * h.p.cap.toNat) := fun Y hY ↦
    ⟨mem_s hY, nd2.2.2 Y hY _ (List.mem_append_left _ hPm)⟩
  have tP : ∀ Y ∈ HashTable.block 24 h.ctrl h.t.mask, Y ∈ h.blocks ++ bl0 ∧ Y ≠ (h.p.ptr, 8 * h.p.cap.toNat) :=
    fun Y hY ↦ ⟨mem_t hY, fun e ↦ nd3.2.2 _ hPm Y hY e.symm⟩
  have oP : ∀ Y ∈ bl0, Y ∈ h.blocks ++ bl0 ∧ Y ≠ (h.p.ptr, 8 * h.p.cap.toNat) := fun Y hY ↦
    ⟨List.mem_append_right _ hY, fun e ↦ nd1.2.2 _ (List.mem_append_right _ (List.mem_append_left _ hPm)) Y hY e.symm⟩
  have sI : ∀ Y ∈ h.blocks, Y ∈ h.blocks ++ bl0 ∧ Y ≠ Xi := fun Y hY ↦
    ⟨List.mem_append_left _ hY, nd1.2.2 Y hY _ hXi⟩
  have inP : ∀ {a}, InRange (h.p.ptr + BitVec.ofNat 64 (8 * w)) 8 a → InRange h.p.ptr (8 * h.p.cap.toNat) a :=
    fun hh ↦ in_block (by omega) hh
  have inI : ∀ {a}, InRange (Xi.1 + BitVec.ofNat 64 (4 * j)) 4 a → InRange Xi.1 Xi.2 a := fun hh ↦ in_block hj hh
  refine ⟨fun d hd ↦ hd.2.pop w hwp, hsum, Nat.lt_trans hw hS.ok.lt32, fun d d' hd hs h1 h2 ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hM1 d d' hd.1 (fun a ha hn ↦ hs a (ha.mono fun _ hX ↦ List.mem_append_right _ hX)
      (fun hh ↦ off_block he hrt hPb oP ha (inP hh)) hn) h2
  · exact strs_held hS.ok.sLe d d' (fun a ha ↦ hs a (ha.mono fun _ ↦ mem_s)
      (fun hh ↦ off_block he hrt hPb sP ha (inP hh))
      fun hh ↦ off_block he hrt hXb (fun Y hY ↦ sI Y (List.mem_append_left _ hY)) ha (inI hh)) hd.2.str
  · intro i hi
    rw [List.length_set] at hi
    by_cases hiw : w = i
    · subst hiw
      rw [List.getElem_set_self]
      exact h1
    · rw [List.getElem_set_ne hiw]
      refine word_same (hd.2.pop i hi) fun t ht ↦ ?_
      have hil : i < ss.length := by
        rw [← hS.ok.len]
        exact hi
      have hh : Held c (h.p.block 8) (h.p.ptr + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) :=
        held_blk (X := (h.p.ptr, 8 * h.p.cap.toNat)) hPm (o := 8 * i) (n := 8)
          (by show _ ≤ 8 * h.p.cap.toNat; omega) t ht
      refine hs _ (hh.mono fun _ ↦ mem_p) (fun hn ↦ ?_) fun hn ↦ off_block he hrt hXb
        (fun Y hY ↦ sI Y (List.mem_append_right _ (List.mem_append_left _ hY))) hh (inI hn)
      -- two words of `pops`
      unfold NoWrap at hnw
      have e1 : (h.p.ptr + BitVec.ofNat 64 (8 * w)).toNat = h.p.ptr.toNat + 8 * w :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have e2 : (h.p.ptr + BitVec.ofNat 64 (8 * i + t)).toNat = h.p.ptr.toNat + (8 * i + t) :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have hn' : InRange (h.p.ptr + BitVec.ofNat 64 (8 * w)) 8 (h.p.ptr + BitVec.ofNat 64 (8 * i + t)) := by
        rw [← addr_add]
        exact hn
      rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2] at hn'
      omega
  · exact tab_held hS.ok.rep (fun h0 ↦ (hS.ok.stat h0).1) hS.ok.key d d' (fun a ha ↦ hs a (ha.mono fun _ ↦ mem_t)
      (fun hh ↦ off_block he hrt hPb tP ha (inP hh))
      fun hh ↦ off_block he hrt hXb (fun Y hY ↦ sI Y (List.mem_append_right _ (List.mem_append_right _ hY))) ha
        (inI hh))
      hd.2.tab

/-- **The streams' state after them**: the pops of one stream changed. -/
theorem StrA.count (hS : StrA c bl0 M0 h ss ps tm) (hM : HeldM c bl0 M1) (w x : Nat) :
    StrA c bl0 M1 h ss (ps.set w x) tm :=
  ⟨{ hS.ok with len := by rw [List.length_set]; exact hS.ok.len }, hS.nd, hM⟩

#guard_axioms name_look
#guard_axioms StrA.hitW

end

end ProverX64V3Clmul.Execute.ExecOnce
