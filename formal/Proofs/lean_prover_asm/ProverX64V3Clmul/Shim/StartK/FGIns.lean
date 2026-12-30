module

public import ProverX64V3Clmul.Shim.StartK.Insert
public import ProverX64V3Clmul.Shim.StartK.FGPush
public import ProverX64V3Clmul.Shim.StartK.FGMapIns
public import ProverX64V3Clmul.Shim.StartK.FGEdgesF

/-!
# `start`'s phase F: the run's list inserted (`pushed` to `ins`)

The run's last hint pushed, `insert` of the list at the run's `pc` into the hint map
(`HintsInsertSpec`): the map holds one list more, owns the list's blocks, has room for one fewer.
- `nw_frame`, `nw_stack`, `apart_frame_*`, `apart_stack_*`, `apart_fresh_static`: a call's regions
  apart (the frame's objects, the callees' stack, a block `start` owns, a static);
- `block_eq`, `RawTableAtBy.frame`: the table's block, the table in memory that agrees on it;
- `FCore.remap`: `FCore` with another map;
- `pushed_ins`: `insert`'s call, at `ins`;
- `pushed_step`: after `push_mut`, the run's next record at `hint` or its list inserted at `ins`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.HashTable
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Model.End.Repr (RHintAt VecBody elemAddr)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions BlocksLive)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-! ## The table -/

/-- An allocated table's block: its `mask + 1` buckets of 32 bytes, then its control bytes. -/
theorem block_eq (ctrl : BitVec 64) {mask : Nat} (hm : mask ≠ 0) :
    block 32 ctrl mask = [(ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)] := by
  unfold block ctrlOff
  simp only [hm, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, and_true]
  have e : (32 * (mask + 1) + 15) / 16 * 16 = 32 * (mask + 1) := by omega
  rw [e]
  exact ⟨rfl, by omega⟩

/-- **The hint map's table in memory that agrees** on its header and its block. -/
theorem RawTableAtBy.frame {d d' : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
    (hraw : RawTableAtBy 32 hintE d a ctrl t) (hhdr : AgreeAt d d' a 48)
    (hT : AgreeAt d d' (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1))) (33 * (t.mask + 1) + 16)) :
    RawTableAtBy 32 hintE d' a ctrl t := by
  have hp0 := hhdr.wordAt (o := 0) (by omega) (by simpa using hraw.ptr)
  simp only [BitVec.add_zero] at hp0
  refine ⟨hp0, hhdr.wordAt (by omega) hraw.mask, hhdr.wordAt (by omega) hraw.growth,
    hhdr.wordAt (by omega) hraw.items, hraw.align, fun j hj ↦ ?_, fun i hi hfi ↦ ?_⟩
  · unfold ProverAsm.Runtime.HashTable.ctrlLen at hj
    rw [ctrl_addr ctrl t.mask j, hT _ (by omega), ← ctrl_addr]
    exact hraw.ctrlBytes j hj
  · have hb : AgreeAt d d' (ProverAsm.Runtime.HashTable.bucketAt ctrl 32 i) 32 := by
      unfold ProverAsm.Runtime.HashTable.bucketAt
      rw [bucket_addr ctrl hi]
      exact hT.shift (by
        have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
        omega)
    obtain ⟨h0, h1, h2, h3⟩ := hraw.elems i hi hfi
    refine ⟨(hb.u32 (by omega)).trans h0, ?_, ?_, ?_⟩
    · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h1
    · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h2
    · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h3

/-- **`FCore` with another map**: memory that agrees on the names' and the instructions' blocks,
`SBase` there, the map `m'` there with room for `lists'`. -/
theorem FCore.remap [Kraken.Labels] {c : SC} {g : Nat → BitVec 64} {d d' : MachineData}
    {names : List String} {prog : List Op} {m m' : List (Nat × List RHint)} {lists lists' : Nat}
    {arms : List Nat} {more more' : List HeapBlock} (hF : FCore c g d names prog m lists arms more)
    (hblk : Agree d.dmem d'.dmem (nameOpBlocks g))
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d'.dmem c.mapA ++ more') d')
    (hmap : MapRoom c d'.dmem c.mapA m' lists') :
    FCore c g d' names prog m' lists' arms more' := by
  obtain ⟨hb0, hN, hO, hS, -, hA⟩ := hF
  have hR : ∀ a, c.R a → (c.m0.dmem.get? a).isSome → d'.dmem.get? a = d.dmem.get? a :=
    fun a hr hm ↦ (hb.2.2.1 a hr hm).trans (hb0.2.2.1 a hr hm).symm
  refine ⟨hb, ?_, ?_, hS, hmap, hA⟩
  · obtain ⟨h32, h30, hle, hcap, hNA, hNR⟩ := hN
    have hsl : AgreeAt d.dmem d'.dmem (g 31) (16 * names.length) := by
      by_cases hc : (g 30).toNat = 0
      · have : names.length = 0 := by omega
        rw [this]
        exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      · have hmem : (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks g := by
          unfold nameOpBlocks vecBlock
          simp [hc]
        exact fun i hi ↦ hblk _ hmem i (by show i < 16 * (g 30).toNat; omega)
    have hf0 : ∀ j (hj : j < names.length),
        fieldOf d'.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 =
          fieldOf d.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 := fun j hj ↦
      (hsl.shift (o := 16 * j) (m := 16) (by omega)).field (by omega)
    refine ⟨h32, h30, hle, hcap, NamesAt.frame hNA hsl fun j hj i hi ↦ ?_, fun j hj i hi ↦ ?_⟩
    · have hx := hNR j hj i (by simpa [ByteArray.length_toList] using hi)
      exact hR _ hx.1 hx.2
    · rw [hf0 j hj]
      exact hNR j hj i hi
  · refine OpsVec.frame hO fun hc ↦ ?_
    have hmem : (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
      unfold nameOpBlocks vecBlock
      simp [hc]
    exact hblk _ hmem

section
variable [Host] {c : SC}

/-! ## A call's regions apart -/

theorem nw_frame (h : SHyp c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ fsz + 8) :
    NoWrap (c.base + BitVec.ofNat 64 o) n := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem nw_stack (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base) :
    NoWrap (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  unfold NoWrap
  rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem apart_frame_frame (h : SHyp c) {o n o' n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (hon : o + n ≤ fsz + 8)
    (hon' : o' + n' ≤ fsz + 8) (hap : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (c.base + BitVec.ofNat 64 o) n (c.base + BitVec.ofNat 64 o') n' := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem apart_frame_fresh (h : SHyp c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ fsz + 8)
    {b : BitVec 64} {k : Nat} (hnw : NoWrap b k) (hk : 0 < k)
    (hf : ∀ i < k, c.rc.Fresh (b + BitVec.ofNat 64 i)) :
    Apart (c.base + BitVec.ofNat 64 o) n b k :=
  apart_of_bytes (nw_frame h hn hon) hnw hn hk fun i hi hin ↦
    (held_inFrame h (inFrame_of h hn hon hin)).not_fresh (hf i hi)

theorem apart_frame_static (h : SHyp c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ fsz + 8)
    {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) (hr2 : 0 < r.2) :
    Apart (c.base + BitVec.ofNat 64 o) n r.1 r.2 :=
  apart_of_bytes (nw_frame h hn hon) (static_facts h hr).1 hn hr2 fun _ hi hin ↦
    (static_quiet h hr hi).2.1 (frame_scratch h (inFrame_of h hn hon hin))

theorem apart_stack_fresh (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base)
    {b : BitVec 64} {k : Nat} (hnw : NoWrap b k) (hk : 0 < k)
    (hf : ∀ i < k, c.rc.Fresh (b + BitVec.ofNat 64 i)) :
    Apart (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) b k :=
  apart_of_bytes (nw_stack h hrsp) hnw (by omega) hk fun i hi hin ↦
    scratchRet_not_fresh h hrsp hin (hf i hi)

theorem apart_stack_static (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base)
    {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) (hr2 : 0 < r.2) :
    Apart (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) r.1 r.2 :=
  apart_of_bytes (nw_stack h hrsp) (static_facts h hr).1 (by omega) hr2 fun _ hi hin ↦
    (static_quiet h hr hi).2.1 (scratchRet_stack h hrsp hin)

theorem apart_fresh_static (h : SHyp c) {b : BitVec 64} {k : Nat} (hnw : NoWrap b k) (hk : 0 < k)
    (hf : ∀ i < k, c.rc.Fresh (b + BitVec.ofNat 64 i)) {r : BitVec 64 × Nat}
    (hr : r ∈ staticRegions) (hr2 : 0 < r.2) : Apart b k r.1 r.2 :=
  apart_of_bytes hnw (static_facts h hr).1 hk hr2 fun _ hi hin ↦ by
    obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin
    exact (static_quiet h hr hi).1 (he ▸ hf j hj)

/-! ## `insert`'s call -/

theorem fa_cons {α : Type} {p : α → Prop} {a : α} {l : List α} (h1 : p a) (h2 : ∀ x ∈ l, p x) :
    ∀ x ∈ a :: l, p x := List.forall_mem_cons.mpr ⟨h1, h2⟩

theorem fa_nil {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := fun _ h ↦ (List.not_mem_nil h).elim

/-- A leaf's condition that two values are equal, through `not`. -/
theorem cond_notF [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 a b)).eval env = false) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

/-- `insert`'s results' words: `None` at `16(%rsp)` (ghost `83`), the map's header at `608(%rsp)`
(ghosts `44` to `47`). -/
def insM : List (Nat × Nat × Nat) :=
  [(0, 24, 83), (0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)]

theorem insert_pool : ((Kraken.label! ".LCPI22_0").toBitVec, 16) ∈ staticRegions := by
  simp [staticRegions, startRo, ProverAsm.Runtime.HashTable.poolRegions, rehashPools,
    insertPools, decodeHintPools]

theorem insert_poolRegions :
    poolRegions insertPools = [((Kraken.label! ".LCPI22_0").toBitVec, 16)] := by
  simp [poolRegions, insertPools]

/-- **`insert`** of the run's list at its `pc` into the hint map, the run's last hint pushed: at
`ins`, the map holding the list too, `start` leading to the lists' loop past the run. -/
theorem pushed_ins (h : SHyp c) (hins : HintsInsertSpec c.H c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c pushed (PPushed c) g s) {s1 : MachineState}
    (hm : Match (pushed.envAt c.k g s.data) wPushed.S1 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551528) (.var 73)) (.lit 0)).not).eval
      (pushed.envAt c.k g s.data) = false)
    (hpc : Stop.Ok (pushed.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Isa.IsaRHintInsert.entryLabel 412)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c ins (PIns c) (gC σPushed1_ins [] insM (pushed.envAt c.k g s.data) s2.data)
        s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, acc, hR, hne, h60, h62, h77, hpos, hle, h72, h73,
    hlead, h74, h76, h75, h75a, hcap, hbody, hF⟩ := hA.p
  have henv : (pushed.envAt c.k g s.data).vars = g := rfl
  obtain ⟨i, hrest, h61⟩ := hR.1
  obtain ⟨hlen, h32⟩ := rest_facts h hrest hne
  have hrl := runLen_le rest
  -- The run's last record pushed: RBP is `88`.
  have hfin : acc.length = runLen rest := by
    have heq := cond_notF hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at heq
    by_contra hne'
    have hlt' : acc.length < runLen rest := by omega
    rw [h73, show runLen rest - (acc.length - 1) = (runLen rest - acc.length) + 1 by omega] at heq
    have h88 := addNeg88 (k := runLen rest - acc.length) (lt64_88 (by omega))
    simp only [BinOp.apply, low_W64, ext_W64] at h88
    rw [h88] at heq
    have h0 := congrArg BitVec.toNat heq
    have hk : 88 * (runLen rest - acc.length) < 2 ^ 64 := lt64_88 (by omega)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h0
    generalize hN : (2 : Nat) ^ 64 = N at h0 hk
    rw [Nat.mod_eq_of_lt hk, Nat.zero_mod] at h0
    omega
  have hrs : pushed.rs.take 6 = baseRs := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0, hrdx0, hrcx0⟩ := ckPushed1_ins
  have hw := callOk2_ww hok
  have hclim : limOk pushed [(0, 24, 48), (0, 616, 648)] = true := by decide +kernel
  have hfr0 : (pushed.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hb0 : (pushed.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 616 := leaf_ptr0 rfl hA.fixed hm hrsi0
  have hrcx : reg s1.data .rcx = c.base + BitVec.ofNat 64 336 := leaf_ptr0 rfl hA.fixed hm hrcx0
  have hmapA : c.mapA = c.base + BitVec.ofNat 64 616 := rfl
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- The run's `pc`, the key.
  obtain ⟨hpcs, -, hsort⟩ := checkPcs_sorted _ _ _ _ _ _ hR.2.1
  obtain ⟨first, tl, hft⟩ := List.exists_cons_of_ne_nil hne
  have hpcf : pcOf (rest.getD 0 []) = pcW first := by rw [hft]; rfl
  have hpclt : pcOf (rest.getD 0 []) < 2 ^ 32 := by
    have := hpcs first (by rw [hft]; exact List.mem_cons_self)
    have := hR.2.2.2
    rw [hpcf]; omega
  set pc := pcOf (rest.getD 0 []) with hpcd
  have hrdx : (reg s1.data .rdx).toNat % 2 ^ 32 = pc := by
    show (s1.data.regs.get64 .rdx).toNat % 2 ^ 32 = pc
    rw [hm.regs .rdx _ hrdx0, ev_trunc32, BitVec.toNat_ofNat]
    show ((g 62).toNat % 2 ^ 32) % 2 ^ 64 % 2 ^ 32 = pc
    rw [h62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pc < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hpclt, Nat.mod_eq_of_lt (show pc < 2 ^ 64 by omega), Nat.mod_eq_of_lt hpclt]
  set key := UInt32.ofNat ((reg s1.data .rdx).toNat % 2 ^ 32) with hkeyd
  have hkeyN : key.toNat = pc := by
    have hlt' : (reg s1.data .rdx).toNat % 2 ^ 32 < UInt32.size := Nat.mod_lt _ (by decide)
    rw [hkeyd, UInt32.toNat_ofNat_of_lt' hlt', hrdx]
  have hnew : ∀ e ∈ m, e.1 ≠ pc := fun e he he' ↦ by
    have := hR.2.2.1 e he first (by rw [hft]; exact List.mem_cons_self)
    rw [show first.getD 0 0 = pc from hpcf.symm] at this
    omega
  -- The list.
  set cap := (g 74).toNat with hcapd
  set p := (g 75).toNat with hpd
  set len := acc.length with hlend
  have hcap0 : cap ≠ 0 := by omega
  set Bf : HeapBlock := (BitVec.ofNat 64 p, 40 * cap) with hBfd
  set AB := ProverAsm.Model.End.arrayBlocks 40 p len (ProverAsm.Model.End.rhintBlocks s.data.dmem)
    with hABd
  have hLs : listBlocks s.data.dmem cap p len = AB ++ [Bf] := by
    show AB ++ vecBlock 40 cap p = AB ++ [Bf]
    unfold vecBlock
    simp only [hcap0, ↓reduceIte]
    rfl
  -- The map, its table's block.
  obtain ⟨⟨ctrl, t, mp, hraw, hrep, htok, hitems, hnd, hlt, hfull⟩, hgr, -⟩ := hF.map
  have h1 : 1 ≤ lists := hR.lists_pos hne
  have hmask0 : t.mask ≠ 0 := by
    have := MapRoom.mask_ne hF.map h1
    rwa [(raw_fields hraw).2.2.1] at this
  obtain ⟨hcB, hc0, hc1, hc2, hc3⟩ := raw_fields hraw
  set TBL : HeapBlock := (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16)
    with hTBLd
  set X := nameOpBlocks (lo g) ++ hintsBlocks s.data.dmem c.mapA with hXd
  have hitems0 : t.items = (fullIdx t).length := by rw [hrep.items, count_none]
  have hHB : hintsBlocks s.data.dmem c.mapA =
      (fullIdx t).flatMap (fun i ↦ listBlocks s.data.dmem (t.val i).1 (t.val i).2.1 (t.val i).2.2) ++
        [TBL] := hintsBlocks_full hraw hmask0 hitems0
  obtain ⟨-, ⟨σ0, hn0, ht0, -⟩, -, -, -⟩ := hF.base
  have hTBLH : TBL ∈ hintsBlocks s.data.dmem c.mapA := by
    rw [hHB]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hTBLX : TBL ∈ X := List.mem_append_right _ hTBLH
  have hTBLm : TBL ∈ X ++ listBlocks s.data.dmem cap p len := List.mem_append_left _ hTBLX
  have hBfm : Bf ∈ X ++ listBlocks s.data.dmem cap p len := by
    rw [hLs]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hTl := (ht0.2 TBL hTBLm).1
  have hTmap := hn0.2.1.2.2 TBL hTl
  have hTfresh : ∀ j < TBL.2, c.rc.Fresh (TBL.1 + BitVec.ofNat 64 j) := (ht0.2 TBL hTBLm).2.1
  let T : BitVec 64 → Prop := fun a ↦ InRegions (block 32 ctrl t.mask) a
  have hT : ∀ a, T a → c.rc.Fresh a := fun a ha ↦ by
    obtain ⟨r, hr, hin⟩ := ha
    rw [block_eq ctrl hmask0, List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hTmap.2.1 hin
    exact hTfresh j hj
  have hnotT : ∀ b ∈ X ++ listBlocks s.data.dmem cap p len, b ≠ TBL → ∀ j < b.2,
      ¬ T (b.1 + BitVec.ofNat 64 j) := fun b hb hne' j hj hT' ↦ by
    obtain ⟨r, hr, hin⟩ := hT'
    rw [block_eq ctrl hmask0, List.mem_singleton] at hr
    subst hr
    obtain ⟨k, hk, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hTmap.2.1 hin
    exact live_apart hn0.2.1 (ht0.2 b hb).1 hTl hne' hj hk he
  have hnd0 : (X ++ listBlocks s.data.dmem cap p len).Nodup := ht0.1
  have hneL : ∀ b ∈ listBlocks s.data.dmem cap p len, b ≠ TBL := fun b hb he ↦
    List.disjoint_of_nodup_append hnd0 hTBLX (he ▸ hb)
  have hndH : (hintsBlocks s.data.dmem c.mapA).Nodup :=
    ((List.nodup_append.mp hnd0).1).sublist (List.sublist_append_right _ _)
  have hneH : ∀ b ∈ (fullIdx t).flatMap
      (fun i ↦ listBlocks s.data.dmem (t.val i).1 (t.val i).2.1 (t.val i).2.2), b ≠ TBL :=
    fun b hb he ↦ by
      rw [hHB] at hndH
      exact List.disjoint_of_nodup_append hndH hb (he ▸ List.mem_singleton_self _)
  have hneX : ∀ b ∈ nameOpBlocks (lo g), b ≠ TBL := fun b hb he ↦ by
    have hndX := (List.nodup_append.mp hnd0).1
    exact List.disjoint_of_nodup_append hndX hb (he ▸ hTBLH)
  -- The list's header at `328(%rsp)`, kept by the leaf.
  have hfsel : ∀ (d : DataMem), (∀ i, 336 ≤ i → i < 360 →
      d.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) →
      fieldOf d (c.base + BitVec.ofNat 64 336) 0 = cap ∧
        fieldOf d (c.base + BitVec.ofNat 64 336) 1 = p ∧
        fieldOf d (c.base + BitVec.ofNat 64 336) 2 = (g 76).toNat := fun d hd ↦ by
    rw [fieldOf_frame d 336 1, fieldOf_frame d 336 2]
    refine ⟨frame_field (A := pushed) (X := 328) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega),
      frame_field (A := pushed) (X := 336) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega),
      frame_field (A := pushed) (X := 344) rfl hA (by decide) fun i hi ↦ hd _ (by simp only [slot]; omega)
        (by simp only [slot]; omega)⟩
  have hnl : ∀ o, 8 ≤ o → o < fsz + 8 →
      ¬ InLim (pushed.envAt c.k g s.data) [(0, 0, 8)] (c.base + BitVec.ofNat 64 o) := fun o h8 ho ↦
    frame_not_lim h hrs hA.fixed (by decide) ho (by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp only; omega)
  -- The map's header: its words `4` and `5`, the keys.
  have hlt64 : ∀ k, fieldOf s.data.dmem c.mapA k < 2 ^ 64 := fun k ↦ LibcWitness.wordOf_lt _ _
  let k0 := BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 4)
  let k1 := BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 5)
  let v : VecWords := (cap, p, len)
  have hnone : mp key = none := by
    cases hmk : mp key with
    | none => rfl
    | some w =>
      obtain ⟨j, hj, hkj⟩ := List.mem_map.mp ((mem_keys hrep).mpr (by rw [hmk]; rfl))
      obtain ⟨hj1, hj2⟩ := mem_fullIdx.mp hj
      obtain ⟨e, he, hke, -⟩ := hfull j hj1 hj2
      rw [hkj, hkeyN] at hke
      exact absurd hke.symm (hnew e he)
  refine plain_call h hrs rfl hA hF.base (fun r _ _ h6 hr ↦ absurd (regions_lt hr)
      (by show ¬ r < 6; omega)) hm hpc hw hlim hrsp0
    (Pc := fun σ ↦ InsertPre c.H c.rt c.S σ k0 k1 ctrl t mp v)
    (Qc := fun σ ↦ InsertPost c.H c.rt c.S σ k0 k1 ctrl t mp v)
    (fun σ ↦ hins σ k0 k1 ctrl t mp v) rfl (res := []) (resM := insM) hok (by decide) rfl rfl hcv
    hclim (by decide) (T := T) hT (fun _ ↦ []) (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_)
    fun σ d2 hb1 hn1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    have hS1 : ∀ o, 8 ≤ o → o < fsz + 8 →
        s1.data.dmem.get? (c.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun o h8 ho ↦ hsame _ (hnl o h8 ho)
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hS1 i (by omega) (by omega)
    have hhdr : AgreeAt s.data.dmem s1.data.dmem c.mapA 48 := fun i hi ↦ by
      show s1.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hS1 _ (by simp only [slot]; omega) (by simp only [slot]; omega)
    have hTag : AgreeAt s.data.dmem s1.data.dmem TBL.1 TBL.2 := fun j hj ↦
      hsame _ (fresh_not_lim h hrs hA.fixed hlim (hTfresh j hj))
    have hraw1 := RawTableAtBy.frame hraw hhdr hTag
    have hsc := h.statics.2.1 s1.data.dmem hag.1
    have hTl1 : TBL ∈ σ.live := (ht.2 TBL hTBLm).1
    have hTm1 := hn.2.1.2.2 TBL hTl1
    have hTpos : 0 < TBL.2 := by show 0 < 33 * (t.mask + 1) + 16; omega
    obtain ⟨hmA, hnwA, hapA, hnoA, hgA⟩ :=
      obj_frame h hn hkp hrsp (o := 616) (n := 48) (by decide) (by decide) (by decide)
    obtain ⟨hmO, hnwO, hapO, hnoO, hgO⟩ :=
      obj_frame h hn hkp hrsp (o := 24) (n := 24) (by decide) (by decide) (by decide)
    obtain ⟨hmV, hnwV, hapV, hnoV, -⟩ :=
      obj_frame h hn hkp hrsp (o := 336) (n := 24) (by decide) (by decide) (by decide)
    have hPL := insert_pool
    have hfT : ∀ j < TBL.2, c.rc.Fresh (TBL.1 + BitVec.ofNat 64 j) := (ht.2 TBL hTBLm).2.1
    refine ⟨?_, ?_⟩
    · -- `InsertPre`.
      show InsertPre c.H c.rt c.S σ k0 k1 ctrl t mp v s1.data
      unfold InsertPre
      dsimp only
      rw [hrsi, hrdi, hrcx, ← hmapA, regions, ite_eq_right hmask0, block_eq ctrl hmask0,
        insert_poolRegions]
      simp only [List.cons_append, List.nil_append]
      refine ⟨hdf, hpre, hmA, hmO, hmV, hraw1, hrep, ?_, ?_, ?_, by rw [← hc2]; omega, ?_, ?_, by rw [f0],
        by rw [f1], by rw [f2, h76], ?_, ?_, ?_, ?_⟩
      · rw [hhdr.field (k := 4) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt64 4)]
      · rw [hhdr.field (k := 5) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt64 5)]
      · exact hnone
      · intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨hTl1, hTm1.1, hTm1.2.1⟩
      · exact hsc.2.2.2.2.2.2.2.2.2.2.2.1
          |> fun hp q hq ↦ hp q (List.mem_append_left _ (List.mem_append_right _ hq))
      · -- The six regions apart.
        have aAO : Apart (c.base + BitVec.ofNat 64 616) 48 (c.base + BitVec.ofNat 64 24) 24 :=
          apart_frame_frame h (by omega) (by omega) (by omega) (by omega) (by omega)
        have aAV : Apart (c.base + BitVec.ofNat 64 616) 48 (c.base + BitVec.ofNat 64 336) 24 :=
          apart_frame_frame h (by omega) (by omega) (by omega) (by omega) (by omega)
        have aOV : Apart (c.base + BitVec.ofNat 64 24) 24 (c.base + BitVec.ofNat 64 336) 24 :=
          apart_frame_frame h (by omega) (by omega) (by omega) (by omega) (by omega)
        have aAT : Apart (c.base + BitVec.ofNat 64 616) 48 TBL.1 TBL.2 :=
          apart_frame_fresh h (by omega) (by omega) hTm1.2.1 hTpos hfT
        have aOT : Apart (c.base + BitVec.ofNat 64 24) 24 TBL.1 TBL.2 :=
          apart_frame_fresh h (by omega) (by omega) hTm1.2.1 hTpos hfT
        have aVT : Apart (c.base + BitVec.ofNat 64 336) 24 TBL.1 TBL.2 :=
          apart_frame_fresh h (by omega) (by omega) hTm1.2.1 hTpos hfT
        have aAP := apart_frame_static h (o := 616) (n := 48) (by decide) (by decide) hPL (by show (0 : Nat) < 16; omega)
        have aOP := apart_frame_static h (o := 24) (n := 24) (by decide) (by decide) hPL (by show (0 : Nat) < 16; omega)
        have aVP := apart_frame_static h (o := 336) (n := 24) (by decide) (by decide) hPL (by show (0 : Nat) < 16; omega)
        have aST := apart_stack_fresh h hrsp hTm1.2.1 hTpos hfT
        have aSP := apart_stack_static h hrsp hPL (by show (0 : Nat) < 16; omega)
        have aTP := apart_fresh_static h hTm1.2.1 hTpos hfT hPL (by show (0 : Nat) < 16; omega)
        refine ⟨fa_cons hnwA (fa_cons hnwO (fa_cons hnwV (fa_cons (nw_stack h hrsp)
          (fa_cons hTm1.2.1 (fa_cons (static_facts h hPL).1 fa_nil))))), ?_⟩
        exact .cons (fa_cons aAO (fa_cons aAV (fa_cons hapA (fa_cons aAT (fa_cons aAP fa_nil)))))
          (.cons (fa_cons aOV (fa_cons hapO (fa_cons aOT (fa_cons aOP fa_nil))))
          (.cons (fa_cons hapV (fa_cons aVT (fa_cons aVP fa_nil)))
          (.cons (fa_cons aST (fa_cons aSP fa_nil)) (.cons (fa_cons aTP fa_nil) (.cons fa_nil .nil)))))
      · rintro q ⟨r, hr, hq⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwA hq; exact hnoA j hj
        rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwO hq; exact hnoO j hj
        rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwV hq; exact hnoV j hj
        rcases List.mem_singleton.mp hr with rfl
        obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (static_facts h hPL).1 hq
        exact fun ho ↦ (static_quiet h hPL hj).1 (hn.2.2.2 _ ho)
      · exact hgA
      · exact hgO
    · -- The post: `insert` writes the header, `out` and the table, allocates nothing.
      rintro m' ⟨hdf', σ', t', hrp, hng, hlive, -, -, -, -, -, hH⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ ?_, hng, by rw [hlive]; rfl, List.nodup_nil,
        fun _ hb ↦ (List.not_mem_nil hb).elim⟩
      rw [hrsi, hrdi] at ha
      rcases ha with ha | ha | ha
      · refine .inl ⟨(0, 616, 648), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 616).toNat = c.base.toNat + 616 :=
          toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · refine .inl ⟨(0, 24, 48), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
          toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · exact .inr ha
  · ------------------------------------------------------------------ `ins`' facts
    obtain ⟨hdf', σ', t', hrp, hng, hlive, hraw', hrep', hmask, hgrow, hout, hH⟩ := hq
    rw [hrsi, ← hmapA] at hraw'
    rw [hrdi] at hout
    have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    -- The frame off `insert`'s writes kept.
    have hfrK : ∀ o, 8 ≤ o → o < fsz + 8 → (o < 24 ∨ 48 ≤ o) → (o < 616 ∨ 648 ≤ o) →
        d2.dmem.get? (c.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun o h8 ho h1' h2' ↦ hfr _
        (inFrame_of h (o := o) (n := 1) (by decide) (by omega) (by
          show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
          simp))
        (frame_not_lim h hrs hA.fixed (by decide) ho (by
          intro q hq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl <;> simp only <;> omega))
        (hnl o h8 ho)
    have hk45 : ∀ k, 4 ≤ k → k < 6 → fieldOf d2.dmem c.mapA k = fieldOf s.data.dmem c.mapA k :=
      fun k hk4 hk6 ↦ ProverAsm.Runtime.wordOf_congr fun j hj ↦ by
        show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 (8 * k) +
          BitVec.ofNat 64 j) = s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) +
            BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j)
        rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
        exact hfrK _ (by simp only [slot]; omega) (by simp only [slot]; omega)
          (by simp only [slot]; omega) (by simp only [slot]; omega)
    -- The blocks off the table kept.
    have hkeep : ∀ b ∈ X ++ listBlocks s.data.dmem cap p len, b ≠ TBL →
        AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb hne' j hj ↦
      hblk b hb j hj (hnotT b hb hne' j hj)
    have hLag : ∀ b ∈ listBlocks s.data.dmem cap p len, AgreeAt s.data.dmem d2.dmem b.1 b.2 :=
      fun b hb ↦ hkeep b (List.mem_append_right _ hb) (hneL b hb)
    have hbuf : AgreeAt s.data.dmem d2.dmem (BitVec.ofNat 64 p) (40 * cap) := hLag Bf (by
      rw [hLs]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have hlenle : len ≤ cap := hbody.1
    have hL2 : listBlocks d2.dmem cap p len = listBlocks s.data.dmem cap p len :=
      listBlocks_congr hlenle hbuf
    have hbody2 : VecBody d2.dmem 40 8 (RHintAt d2.dmem) cap p acc :=
      VecBody.frame hbody (fun _ ↦ hbuf) fun j hj hae hr ↦ RHintAt.frame hae (fun b hb ↦ hLag b (by
        unfold listBlocks
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩))) hr
    have hagB : ∀ i ∈ fullIdx t, ∀ b ∈ listBlocks s.data.dmem (t.val i).1 (t.val i).2.1 (t.val i).2.2,
        AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun i hi b hb ↦ by
      have hbF : b ∈ (fullIdx t).flatMap
          (fun i ↦ listBlocks s.data.dmem (t.val i).1 (t.val i).2.1 (t.val i).2.2) :=
        List.mem_flatMap.mpr ⟨i, hi, hb⟩
      refine hkeep b (List.mem_append_left _ (List.mem_append_right _ ?_)) (hneH b hbF)
      rw [hHB]; exact List.mem_append_left _ hbF
    obtain ⟨hMH, hperm⟩ := map_insert hraw hrep htok hitems hnd hlt hfull hraw' hrep' hmask hmask0
      (hk45 4 (by decide) (by decide)) (hk45 5 (by decide) (by decide)) hnone (by rw [hkeyN]; exact hpclt)
      (by rw [hkeyN]; exact hnew) hbody2 hagB
    rw [hkeyN] at hMH
    rw [hL2] at hperm
    -- `SBase` with the map owning the list.
    simp only [List.append_nil] at hb2
    have hbX : SBase c (nameOpBlocks (lo g) ++ hintsBlocks d2.dmem c.mapA ++ []) d2 := by
      refine SBase.perm ?_ hb2
      rw [List.append_nil, List.append_assoc]
      exact List.Perm.append_left _ hperm.symm
    obtain ⟨hcB', hc0', hc1', hc2', -⟩ := raw_fields hraw'
    have hroom : MapRoom c d2.dmem c.mapA (m ++ [(pc, acc)]) (lists - 1) :=
      ⟨hMH, by rw [hc2']; omega, fun h0 ↦ absurd (by rw [← hc1', h0]) (hmask ▸ hmask0)⟩
    have hF2 := FCore.remap hF (fun b hb ↦ hkeep b (List.mem_append_left _ (List.mem_append_left _ hb))
      (hneX b hb)) hbX hroom
    -- The ghosts after the call.
    have henv' : ∀ j, j ≠ 83 → j ≠ 44 → j ≠ 45 → j ≠ 46 → j ≠ 47 →
        gC σPushed1_ins [] insM (pushed.envAt c.k g s.data) d2 j = g j := fun j a1 a2 a3 a4 a5 ↦ by
      rw [gC_sv rfl (by simp [insM, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm])]
      unfold sv σPushed1_ins
      by_cases e60 : j = 60
      · subst e60; rfl
      by_cases e61 : j = 61
      · subst e61; rfl
      by_cases e31 : j = 31
      · subst e31; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      unfold fieldOf
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
    have g83 : (gC σPushed1_ins [] insM (pushed.envAt c.k g s.data) d2 83).toNat = 2 ^ 64 - 1 := by
      rw [gC_mem (q := (0, 24, 83)) rfl rfl, hb0, hwd 24 (by omega) (by omega), hout]
    have hlo : ∀ j, 30 ≤ j → j < 44 →
        lo (gC σPushed1_ins [] insM (pushed.envAt c.k g s.data) d2) j = lo g j := fun j h30 h44 ↦ by
      rw [lo_lt (by omega), lo_lt (by omega)]
      exact henv' j (by omega) (by omega) (by omega) (by omega) (by omega)
    -- The records past the run.
    have hdrop := (checkPcs_drop_run hne hR.2.1).2
    have hgt := runLen_drop_gt (first := first) (tl := tl) (by rw [← hft]; exact hsort)
    rw [← hft] at hgt
    have hempty : (rest.take (runLen rest)).drop acc.length = [] := by
      rw [show acc.length = runLen rest from hfin]; exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [hempty, listAt_nil, insertList_fresh hnew] at hlead
    refine ⟨o, names, prog, m ++ [(pc, acc)], lists - 1, arms, rest.drop (runLen rest),
      ⟨⟨i + runLen rest, ?_, ?_⟩, hdrop, fun e he r hr ↦ ?_, hR.2.2.2⟩, ?_, g83, hlead,
      FCore.congr hlo hF2⟩
    · rw [hrest, List.drop_drop]
    · rw [henv' 77 (by decide) (by decide) (by decide) (by decide) (by decide),
        henv' 61 (by decide) (by decide) (by decide) (by decide) (by decide)]
      show BinOp.apply .add .W64 (g 77) (g 61) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h77, h61, ← BitVec.ofNat_add]
      congr 1
      ring
    · rcases List.mem_append.mp he with he | he
      · exact hR.2.2.1 e he r (List.mem_of_mem_drop hr)
      · rw [List.mem_singleton] at he
        subst he
        show pc < pcW r
        rw [hpcf]
        exact hgt r hr
    · rw [henv' 60 (by decide) (by decide) (by decide) (by decide) (by decide), h60,
        List.length_drop]

/-- **After the list's `push_mut`**: the run's next record at `hint`, or the list inserted at
`ins`. -/
theorem pushed_step (h : SHyp c) (hp : Placed code c.k) (hins : HintsInsertSpec c.H c.rt c.S)
    {Q : MachineState → Prop}
    (kHint : ∀ g s, AtS c hint (PHint c) g s → Eventually (step1 Host.exe) Q s)
    (kIns : ∀ g s, AtS c ins (PIns c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c pushed (PPushed c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  refine At2.walk hp hA wPushed ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kHint _ s1 (pushed_hint h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ (pushed_ins h hins hA hm hc.1 hpc).bind fun s2 h2 ↦ kIns _ s2 h2,
      trivial⟩

end

end

end ProverX64V3Clmul.Shim.StartK
