module

public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.StartK.FGDh
public import ProverX64V3Clmul.Shim.StartK.FGCall
public import ProverX64V3Clmul.Shim.StartK.FGArms
public import ProverX64V3Clmul.Shim.StartK.F1

/-!
# `start`'s phase F: `decode_hint`'s call (`hint` to `dh`)

- `quiet`: a byte that is not fresh, not the entry's stack, `res`' or the output's, at a call: not
  the runtime's, not the callees' stack, not the frame, not a leaf's write;
- `arm_word`, `recWords_eq`: the arm sizes' and a record's words, as the input has them;
- `rhintAt_of_restrict`: a hint read through the restriction to its bytes and blocks;
- `FCore.setArms`: `FCore` with other arm sizes;
- `hint_dh`: `decode_hint` on the run's next record, at `DecodeHintSpec`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Model.End.Repr (RHintAt VecBody elemAddr restrict restrict_of_mem)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-! ## Words -/

theorem fg_wordOf_add (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

/-- A word's halves: the `u32`s at `0` and `4`. -/
theorem word_u32s (d : DataMem) (a : BitVec 64) :
    wordOf d a 8 % 2 ^ 32 = DecodeOp.u32At d a 0 ∧ wordOf d a 8 / 2 ^ 32 = DecodeOp.u32At d a 4 := by
  have e := fg_wordOf_add d a 4 4
  have hlo := wordOf_lt_pow d a 4
  unfold DecodeOp.u32At
  rw [BitVec.add_zero]
  rw [show (4 + 4 : Nat) = 8 from rfl] at e
  rw [e]
  have h256 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [h256] at hlo ⊢
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- A mapped word's value. -/
theorem word_toNat' {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    (word d a).toNat = wordOf d a 8 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    ← LibcWitness.wordOf_eq_ofBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]

/-! ## A hint through the restriction -/

/-- **A hint read through the restriction** of memory to its 40 bytes and its blocks is the hint
in memory. -/
theorem rhintAt_of_restrict {d : DataMem} {o : BitVec 64} {x : RHint}
    (hr : RHintAt (restrict d ((o, 40) :: ProverAsm.Model.End.rhintBlocks d o)) o x)
    (hsz : ∀ b ∈ ProverAsm.Model.End.rhintBlocks d o, b.2 ≤ 2 ^ 64) : RHintAt d o x := by
  have hag : AgreeAt (restrict d ((o, 40) :: ProverAsm.Model.End.rhintBlocks d o)) d o 40 :=
    fun i hi ↦ (restrict_of_mem (b := (o, 40)) List.mem_cons_self hi (by omega)).symm
  have hmem : ∀ b ∈ ProverAsm.Model.End.rhintBlocks d o, AgreeAt
      (restrict d ((o, 40) :: ProverAsm.Model.End.rhintBlocks d o)) d b.1 b.2 := fun b hb i hi ↦
    (restrict_of_mem (List.mem_cons_of_mem _ hb) hi (by have := hsz b hb; omega)).symm
  generalize restrict d ((o, 40) :: ProverAsm.Model.End.rhintBlocks d o) = D at hr hag hmem
  have hblk : ProverAsm.Model.End.rhintBlocks D o = ProverAsm.Model.End.rhintBlocks d o := by
    rw [Drop.Hints.rhintBlocks_eq, Drop.Hints.rhintBlocks_eq]
    have e4 := hag.wordOf (o := 0) (w := 4) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e4
    rw [← e4, ← hag.field (k := 1) (by decide), ← hag.field (k := 2) (by decide),
      ← hag.field (k := 3) (by decide)]
  refine RHintAt.frame hag (fun b hb ↦ ?_) hr
  rw [hblk] at hb
  exact hmem b hb

/-- An `RHint`'s blocks are not empty. -/
theorem rhintBlocks_pos (d : DataMem) (e : BitVec 64) :
    ∀ b ∈ ProverAsm.Model.End.rhintBlocks d e, 0 < b.2 := by
  have hv : ∀ size cap ptr, 0 < size → ∀ b ∈ vecBlock size cap ptr, 0 < b.2 := by
    intro size cap ptr hs b hb
    unfold vecBlock at hb
    split at hb
    · exact (List.not_mem_nil hb).elim
    · next h0 =>
      rw [List.mem_singleton] at hb
      subst hb
      exact Nat.mul_pos hs (Nat.pos_of_ne_zero h0)
  rw [Drop.Hints.rhintBlocks_eq]
  split_ifs
  · exact hv _ _ _ (by decide)
  · exact hv _ _ _ (by decide)
  · exact hv _ _ _ (by decide)
  · exact fun _ h ↦ (List.not_mem_nil h).elim

/-- An `RHint`'s blocks: one at most. -/
theorem rhintBlocks_nodup (d : DataMem) (e : BitVec 64) :
    (ProverAsm.Model.End.rhintBlocks d e).Nodup := by
  have hv : ∀ size cap ptr, (vecBlock size cap ptr).Nodup := by
    intro size cap ptr
    unfold vecBlock
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  rw [Drop.Hints.rhintBlocks_eq]
  split_ifs
  · exact hv _ _ _
  · exact hv _ _ _
  · exact hv _ _ _
  · exact List.nodup_nil

/-! ## `FCore` with other arm sizes -/

/-- **`FCore` over other ghosts** that agree from `30` to `41`, with the arm sizes `arms'` at the
new ghosts `42`, `43`. -/
theorem FCore.setArms [Host] {c : SC} {g g' : Nat → BitVec 64} {d : MachineData}
    {names : List String} {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat}
    {arms arms' : List Nat} {more : List HeapBlock} (h : ∀ j, 30 ≤ j → j < 42 → g' j = g j)
    (hF : FCore c g d names prog m lists arms more) (ha : ArmsAt c g' arms') :
    FCore c g' d names prog m lists arms' more := by
  obtain ⟨hb, hn, ho, hs, hm, -⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, hm, ha⟩
  · rw [nameOpBlocks_eq (h 30 (by decide) (by decide)) (h 31 (by decide) (by decide))
      (h 33 (by decide) (by decide)) (h 34 (by decide) (by decide))]
    exact hb
  · unfold NamesVec at hn ⊢
    rw [h 30 (by decide) (by decide), h 31 (by decide) (by decide), h 32 (by decide) (by decide)]
    exact hn
  · unfold OpsVec at ho ⊢
    rw [h 33 (by decide) (by decide), h 34 (by decide) (by decide), h 35 (by decide) (by decide)]
    exact ho
  · unfold StreamsW at hs ⊢
    rw [h 36 (by decide) (by decide), h 37 (by decide) (by decide), h 38 (by decide) (by decide),
      h 39 (by decide) (by decide), h 40 (by decide) (by decide), h 41 (by decide) (by decide)]
    exact hs

section
variable [Host] {c : SC}

/-! ## Bytes no call touches -/

/-- **A quiet byte at a call**: not fresh, not the entry's stack; so not the runtime's, not the
callees' stack, not the frame. Also not `res`' or the output's: no write of a leaf (`quiet_lim`). -/
theorem quiet (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hrsp : rspOf d = c.base) {a : BitVec 64} (hf : ¬ c.rc.Fresh a)
    (hs : ¬ scratchRet c.m0 (c.S + fsz) a) :
    ¬ σ.own a ∧ ¬ scratchRet d c.S a ∧ ¬ InFrame c a := by
  refine ⟨fun h' ↦ hf (hn.2.2.2 a h'), fun h' ↦ hs (scratchRet_stack h hrsp h'), fun h' ↦ hs ?_⟩
  exact frame_scratch h h'

theorem quiet_lim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) {a : BitVec 64} (hs : ¬ scratchRet c.m0 (c.S + fsz) a)
    (hr : ¬ InRange c.res 296 a) (ho : ¬ InRange c.outp 32 a) :
    ¬ InLim (A.env g d ret) lim a := fun hl ↦ by
  rcases lim_cases h hrs hfx hlim hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact hs (frame_scratch0 h ht)
  · exact hr (inRange_ofs _ ht)
  · exact ho (inRange_ofs c.outp (j := 16 + t) (by omega))

/-- An input byte is quiet. -/
theorem area_quiet (h : SHyp c) {a : BitVec 64} (hR : c.R a) (hm : (c.m0.dmem.get? a).isSome) :
    ¬ c.rc.Fresh a ∧ ¬ scratchRet c.m0 (c.S + fsz) a ∧ ¬ InRange c.res 296 a ∧
      ¬ InRange c.outp 32 a := by
  obtain ⟨ho, hs, hr, hout⟩ := h.areas a hR
  exact ⟨Shim.Ctx.not_fresh (c := c.rc) hm ho, hs, hr, hout⟩

/-- A static byte is quiet. -/
theorem static_quiet (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) {i : Nat}
    (hi : i < r.2) :
    ¬ c.rc.Fresh (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet c.m0 (c.S + fsz) (r.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange c.res 296 (r.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange c.outp 32 (r.1 + BitVec.ofNat 64 i) :=
  (static_byte h (List.mem_append_left _ hr) hi).2

/-! ## The arm sizes' and the records' words -/

theorem pA_lt (h : SHyp c) : c.pA < 2 ^ 64 := hdr_lt h (i := 4) (by decide)

/-- **Word `k` of the arm sizes' area**: its bytes the input's and data memory at the entry, the
word the `k`th size, not wrapping. -/
theorem arm_word (h : SHyp c) {k : Nat} (hk : k < c.A.armSizes.length) :
    (∀ t < 8, c.R (BitVec.ofNat 64 (c.pA + 8 * k) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pA + 8 * k) + BitVec.ofNat 64 t)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pA + 8 * k)) 8 = c.A.armSizes.getD k 0 ∧
    c.pA + 8 * c.A.armSizes.length ≤ 2 ^ 64 := by
  have hw : WordArea c.R c.m0.dmem c.pA c.A.armSizes.length c.A.armSizes := h.input.2.2.2.2.1
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hwk := hall k hk
  have ha : at' (BitVec.ofNat 64 c.pA) (8 * k) = BitVec.ofNat 64 (c.pA + 8 * k) := by
    rw [at', BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pA_lt h)] at hb
  refine ⟨fun t ht ↦ ?_, ?_, hb⟩
  · have hbt := hwk.2.1 t (by simp [leBytes]; omega)
    have hR := hwk.2.2 t (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, List.getD_eq_getElem _ _ hk]

/-- **A record's words** in memory that keeps the input's bytes (`SBase`). -/
theorem recWords_eq (h : SHyp c) {todo : List HeapBlock} {d : MachineData} (hb : SBase c todo d)
    {k : Nat} (hk : k < c.A.hints.length) :
    recWords d.dmem (BitVec.ofNat 64 (c.pH + 88 * k)) = c.A.hints.getD k [] := by
  have hlen : (c.A.hints.getD k []).length = 11 := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hints_len h.input _ (List.getElem_mem hk)
  apply List.ext_getElem (by rw [hlen]; simp [recWords])
  intro t h1 h2
  have ht : t < 11 := by simpa [recWords] using h1
  simp only [recWords, List.getElem_map, List.getElem_range]
  have ha : BitVec.ofNat 64 (c.pH + 88 * k) + BitVec.ofNat 64 (8 * t) =
      BitVec.ofNat 64 (c.pH + 8 * (11 * k + t)) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  obtain ⟨hby, hw, -⟩ := hint_word h (k := 11 * k + t) (by omega)
  unfold fieldOf
  rw [ha, Shim.wordOf_congr fun u hu ↦ hb.2.2.1 _ (hby u hu).1 (hby u hu).2, hw,
    flatten_get (hints_len h.input) hk ht, List.getD_eq_getElem _ _ (by omega)]

/-! ## `decode_hint`'s call -/

/-- `decode_hint`'s results' words: the hint at `16(%rsp)` (ghosts `78` to `82`), the arm sizes'
slice at `384(%rsp)` (`42`, `43`). -/
def dhM : List (Nat × Nat × Nat) :=
  [(0, 24, 78), (0, 32, 79), (0, 40, 80), (0, 48, 81), (0, 56, 82), (0, 392, 42), (0, 400, 43)]

/-- The blocks `decode_hint` hands out, in the memory after it: none on a failure (the tag all
ones), else the hint's. -/
def dhNew (o : BitVec 64) (m : MachineData) : List HeapBlock :=
  if DecodeOp.u32At m.dmem o 0 = 2 ^ 32 - 1 then [] else ProverAsm.Model.End.rhintBlocks m.dmem o

theorem hint_regions (g : Nat → BitVec 64) :
    hint.regions g =
      [(g 17, fsz + 8), (g 5, 296), (g 4, 192), (g 3, 32), (g 18, 8), (g 19, 32), (g 72, 88)] :=
  rfl

/-- **`decode_hint`** on the run's next record, at `DecodeHintSpec`: its status, and on success the
hint with its blocks and the arm sizes it left, at `dh`. -/
theorem hint_dh (h : SHyp c) (hdec : DecodeHintSpec c.rt c.S) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c hint (PHint c) g s) {s1 : MachineState}
    (hm : Match (hint.envAt c.k g s.data) wHint.S0 s1.data)
    (hpc : Stop.Ok (hint.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.entryLabel 390)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c dh (PDh c) (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, acc, hR, hne, h60, h62, h77, hlt, h72, h73, hlead,
    h74, h76, h75, h75a, hcap, hbody, hF⟩ := hA.p
  have henv : (hint.envAt c.k g s.data).vars = g := rfl
  have hrs : hint.rs.take 6 = baseRs := rfl
  obtain ⟨i, hrest, h61⟩ := hR.1
  obtain ⟨hlen, h32⟩ := rest_facts h hrest hne
  have hrl := runLen_le rest
  have hkL : i + acc.length < c.A.hints.length := by omega
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0, hrdx0, hrcx0, hr80⟩ := ckHint0_dh
  have hw := callOk2_ww hok
  have hclim : limOk hint [(0, 24, 64), (0, 392, 408)] = true := by decide +kernel
  have hrec : g 72 = BitVec.ofNat 64 (c.pH + 88 * (i + acc.length)) := by
    rw [h72, h61, ← BitVec.ofNat_add]
    congr 1
    ring
  -- Region 6, the record, is held.
  have hheld : ∀ r b n, 6 ≤ r → (hint.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ j < n,
      c.Held (b + BitVec.ofNat 64 j) := fun r b n hr hb j hj ↦ by
    have hr6 : r = 6 := by
      by_contra hne'
      rw [show (hint.envAt c.k g s.data).regions = hint.regions g from rfl, hint_regions,
        List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    subst hr6
    rw [show (hint.envAt c.k g s.data).regions = hint.regions g from rfl, hint_regions] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hrec]
    exact rec_held h hkL hj
  -- The record, the names, the arm sizes left.
  have hcur : ((rest.take (runLen rest)).drop acc.length).getD 0 [] =
      c.A.hints.getD (i + acc.length) [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
      List.getElem?_take_of_lt (by omega), hrest, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  obtain ⟨⟨h32n, h30n, hlen30, hcap30, hNA, hNR, hNB⟩, hON, hSW, hMR, ⟨h43, j0, hj0, hdrop, h42⟩⟩ :=
    (⟨hF.names, hF.ops, hF.streams, hF.map, hF.arms⟩ :
      NamesVec c s.data.dmem (lo g) names ∧ OpsVec s.data.dmem (lo g) prog ∧ StreamsW c (lo g) ∧
        MapRoom c s.data.dmem c.mapA m lists ∧ ArmsAt c (lo g) arms)
  rw [lo_lt (by decide)] at h32n h30n hlen30 hcap30 h43 h42
  rw [lo_lt (by decide)] at hNA hNR
  have hnb : nameOpBlocks (lo g) = nameOpBlocks g :=
    nameOpBlocks_eq (lo_lt (by decide)) (lo_lt (by decide)) (lo_lt (by decide)) (lo_lt (by decide))
  have hfr0 : (hint.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hr8 : reg s1.data .r8 = c.base + BitVec.ofNat 64 392 := leaf_ptr0 rfl hA.fixed hm hr80
  have hrsi : reg s1.data .rsi = g 72 := hm.regs .rsi (.var 72) hrsi0
  have hrdx : reg s1.data .rdx = g 31 := hm.regs .rdx (.var 31) hrdx0
  have hrcx : reg s1.data .rcx = g 32 := hm.regs .rcx (.var 32) hrcx0
  -- The arm sizes left, in the input's area.
  have hAlen : j0 + arms.length = c.A.armSizes.length := by rw [hdrop, List.length_drop]; omega
  have harmw : ∀ j < arms.length,
      (∀ t < 8, c.R (BitVec.ofNat 64 (c.pA + 8 * (j0 + j)) + BitVec.ofNat 64 t) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (c.pA + 8 * (j0 + j)) + BitVec.ofNat 64 t)).isSome) ∧
      wordOf c.m0.dmem (BitVec.ofNat 64 (c.pA + 8 * (j0 + j))) 8 = arms.getD j 0 ∧
      c.pA + 8 * c.A.armSizes.length ≤ 2 ^ 64 := fun j hj ↦ by
    obtain ⟨h1, h2, h3⟩ := arm_word h (k := j0 + j) (by omega)
    refine ⟨h1, ?_, h3⟩
    rw [h2, hdrop]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hpA : arms ≠ [] → areaPtr c.pA c.A.armSizes.length 8 = c.pA := fun hne' ↦ by
    have h0 : ¬ c.A.armSizes.length = 0 := fun h0 ↦ hne' (List.eq_nil_of_length_eq_zero (by omega))
    simp only [areaPtr, h0, ↓reduceIte]
  refine plain_call h hrs rfl hA hF.base hheld hm hpc hw hlim hrsp0
    (Pc := fun σ ↦ DecodeHintPre c.rt c.S σ names arms)
    (Qc := fun σ m m' ↦ DecodeHintPost c.rt c.S σ names arms m m')
    (fun σ ↦ hdec σ names arms) rfl (res := []) (resM := dhM) hok (by decide) rfl rfl hcv hclim
    (by decide) (T := fun _ ↦ False) (fun _ h ↦ h.elim) (dhNew (c.base + BitVec.ofNat 64 24))
    (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_) fun σ d2 hb1 hn1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    have hsF : ∀ i, 8 ≤ i → i < fsz + 8 →
        s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
      fun i h8 hi ↦ hsame _ (frame_not_ret h hrs hA.fixed h8 hi)
    have hfld : ∀ o k, 8 ≤ o → o + 8 * k + 8 ≤ fsz + 8 →
        fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 o) k =
          wordOf s.data.dmem (c.base + BitVec.ofNat 64 (o + 8 * k)) 8 := fun o k h8 hk' ↦ by
      unfold fieldOf
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact Shim.wordOf_congr fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact hsF _ (by omega) (by omega)
    have harm0 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 392) 0 = (g 42).toNat := by
      rw [hfld 392 0 (by omega) (by omega)]
      exact frame_word (A := hint) rfl hA (X := 384) (j := 42) (by decide)
    have harm1 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 392) 1 = (g 43).toNat := by
      rw [hfld 392 1 (by omega) (by omega)]
      exact frame_word (A := hint) rfl hA (X := 392) (j := 43) (by decide)
    -- An input byte reads at the call as at the entry.
    have hR1 : ∀ a, c.R a → (c.m0.dmem.get? a).isSome → s1.data.dmem.get? a = c.m0.dmem.get? a :=
      fun a hr hma ↦ by
        obtain ⟨-, hs, hres, hout⟩ := area_quiet h hr hma
        rw [hsame _ (quiet_lim h hrs hA.fixed hlim hs hres hout)]
        exact hF.base.2.2.1 a hr hma
    -- Bytes no call touches, and the names' slice.
    have hq4 : ∀ a, ¬ c.rc.Fresh a → ¬ scratchRet c.m0 (c.S + fsz) a →
        ¬ σ.own a ∧ ¬ scratchRet s1.data c.S a ∧ ¬ InRange (reg s1.data .rdi) 40 a ∧
          ¬ InRange (reg s1.data .r8) 16 a := fun a hf hs ↦ by
      obtain ⟨h1, h2, h3⟩ := quiet h hn hrsp hf hs
      refine ⟨h1, h2, fun hin ↦ h3 ?_, fun hin ↦ h3 ?_⟩
      · rw [hrdi] at hin; exact inFrame_of h (o := 24) (n := 40) (by decide) (by decide) hin
      · rw [hr8] at hin; exact inFrame_of h (o := 392) (n := 16) (by decide) (by decide) hin
    have hq4f : ∀ a, c.rc.Fresh a → ¬ σ.own a →
        ¬ σ.own a ∧ ¬ scratchRet s1.data c.S a ∧ ¬ InRange (reg s1.data .rdi) 40 a ∧
          ¬ InRange (reg s1.data .r8) 16 a := fun a hf ho ↦ by
      refine ⟨ho, fun hs ↦ scratchRet_not_fresh h hrsp hs hf, fun hin ↦ ?_, fun hin ↦ ?_⟩
      · rw [hrdi] at hin
        exact (held_inFrame h (inFrame_of h (o := 24) (n := 40) (by decide) (by decide) hin)).not_fresh hf
      · rw [hr8] at hin
        exact (held_inFrame h (inFrame_of h (o := 392) (n := 16) (by decide) (by decide) hin)).not_fresh hf
    have hslice : (g 30).toNat ≠ 0 → (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks (lo g) := fun hc ↦ by
      rw [hnb]
      unfold nameOpBlocks vecBlock
      simp [hc]
    have hsl : names.length ≠ 0 → (g 31, 16 * (g 30).toNat) ∈ σ.live ∧
        FreshB c.rc (g 31, 16 * (g 30).toNat) := fun hn0 ↦ by
      obtain ⟨hl, hf, -⟩ := ht.2 _ (List.mem_append_left _ (List.mem_append_left _ (hslice (by omega))))
      exact ⟨hl, hf⟩
    have hslA : AgreeAt s.data.dmem s1.data.dmem (g 31) (16 * names.length) := fun i hi ↦ by
      obtain ⟨-, hf⟩ := hsl (by omega)
      exact hsame _ (fresh_not_lim h hrs hA.fixed hlim (hf i (by omega)))
    have hNA1 : NamesAt s1.data.dmem (g 31) names := NamesAt.frame hNA hslA fun j hj i hi ↦ by
      have hx := hNR j hj i (by simpa [ByteArray.length_toList] using hi)
      exact (hR1 _ hx.1 hx.2).trans (hF.base.2.2.1 _ hx.1 hx.2).symm
    have hsc := h.statics.2.1 s1.data.dmem hag.1
    have hptr : BitVec.ofNat 64 (fieldOf s1.data.dmem (reg s1.data .r8) 0) =
        BitVec.ofNat 64 (areaPtr c.pA c.A.armSizes.length 8 + 8 * j0) := by
      rw [hr8, harm0, h42]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod])
    -- The static tables `decode_hint` reads.
    have hjt0 : ((Kraken.label! ".LJTI18_0").toBitVec, 64) ∈ staticRegions := by
      simp [staticRegions, startRo]
    have hjt1 : ((Kraken.label! ".LJTI18_1").toBitVec, 64) ∈ staticRegions := by
      simp [staticRegions, startRo]
    have hpool : ∀ r ∈ tableRegions decodeHintPools, r ∈ staticRegions := by
      intro r hr
      simp only [tableRegions, decodeHintPools, List.map_cons, List.map_nil,
        List.mem_singleton] at hr
      rw [hr]
      simp [staticRegions, startRo, ProverAsm.Runtime.HashTable.poolRegions, rehashPools,
        insertPools, decodeHintPools]
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, by rw [hrcx]; exact h32n, by rw [hrdx]; exact hNA1,
      by rw [hr8, harm1, h43], fun j hj ↦ ?_, ?_, ?_, ?_, fun r hr ↦ ?_,
      fun p hp ↦ hsc.2.2.2.2.2.2.2.2.2.2.2.1 p (List.mem_append_right _ hp), hsc.2.2.2.2.1,
      hsc.2.2.2.2.2.1⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · rw [hrdi]; exact obj_frame h hn hkp hrsp (o := 24) (n := 40) (by decide) (by decide) (by decide)
      · rw [hr8]; exact obj_frame h hn hkp hrsp (o := 392) (n := 16) (by decide) (by decide) (by decide)
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, hrdi, hr8]
      refine List.pairwise_pair.mpr (.inl ?_)
      show (c.base + BitVec.ofNat 64 24).toNat + 40 ≤ (c.base + BitVec.ofNat 64 392).toNat
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · -- The sizes' words.
      have hne' : arms ≠ [] := fun he ↦ by rw [he] at hj; exact absurd hj (Nat.not_lt_zero _)
      obtain ⟨hby, hwv, -⟩ := harmw j hj
      rw [hptr, hpA hne']
      unfold fieldOf
      have ha : BitVec.ofNat 64 (c.pA + 8 * j0) + BitVec.ofNat 64 (8 * j) =
          BitVec.ofNat 64 (c.pA + 8 * (j0 + j)) := by
        rw [← BitVec.ofNat_add]
        congr 1
        ring
      rw [ha, Shim.wordOf_congr fun t ht ↦ hR1 _ (hby t ht).1 (hby t ht).2]
      exact hwv
    · -- The record's bytes.
      rw [hrsi, hrec]
      exact fun t ht ↦ held_kept hk1 (rec_held h hkL ht)
    · -- The names' slice.
      rw [hrdx]
      intro i hi
      obtain ⟨hl, -⟩ := hsl (by omega)
      have := (hn.2.1.2.2 _ hl).1 i (by omega)
      exact this
    · -- The sizes' area.
      rw [hptr]
      intro i hi
      have hne' : arms ≠ [] := fun he ↦ by rw [he] at hi; simp at hi
      rw [hpA hne']
      obtain ⟨hby, -, -⟩ := harmw (i / 8) (by omega)
      have ha : BitVec.ofNat 64 (c.pA + 8 * j0) + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (c.pA + 8 * (j0 + i / 8)) + BitVec.ofNat 64 (i % 8) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1
        omega
      rw [ha]
      have hb' := hby (i % 8) (by omega)
      exact hk1.getRt (h.areas _ hb'.1).1 hb'.2
    · -- The regions `decode_hint` reads.
      rcases List.mem_cons.mp hr with hr | hr
      · -- The record.
        rw [hr, hrsi, hrec]
        refine ⟨?_, fun t ht ↦ ?_⟩
        · unfold NoWrap
          rw [rec_toNat h hkL]
          exact (rec_byte h hkL (t := 0) (by decide)).2.2
        · obtain ⟨hR', hm', -⟩ := rec_byte h hkL ht
          obtain ⟨hf, hs, -⟩ := area_quiet h hR' hm'
          exact hq4 _ hf hs
      rcases List.mem_cons.mp hr with hr | hr
      · -- The arm sizes.
        rw [hr, hptr]
        by_cases hne' : arms = []
        · rw [hne']
          refine ⟨?_, fun t ht ↦ absurd ht (by simp)⟩
          unfold NoWrap
          have := (BitVec.ofNat 64 (areaPtr c.pA c.A.armSizes.length 8 + 8 * j0)).isLt
          simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
          omega
        · rw [hpA hne']
          obtain ⟨-, -, hbd⟩ := harmw 0 (List.length_pos_iff.mpr hne')
          refine ⟨?_, fun t ht ↦ ?_⟩
          · have hl1 := List.length_pos_iff.mpr hne'
            show (BitVec.ofNat 64 (c.pA + 8 * j0)).toNat + 8 * arms.length ≤ 2 ^ 64
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega
          · simp only at ht
            obtain ⟨hby, -, -⟩ := harmw (t / 8) (by omega)
            have ha : BitVec.ofNat 64 (c.pA + 8 * j0) + BitVec.ofNat 64 t =
                BitVec.ofNat 64 (c.pA + 8 * (j0 + t / 8)) + BitVec.ofNat 64 (t % 8) := by
              rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
              congr 1
              omega
            rw [ha]
            obtain ⟨hf, hs, -⟩ := area_quiet h (hby (t % 8) (Nat.mod_lt _ (by decide))).1
              (hby (t % 8) (Nat.mod_lt _ (by decide))).2
            exact hq4 _ hf hs
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr]
        exact ⟨(static_facts h hjt0).1, fun t ht ↦ hq4 _ (static_quiet h hjt0 ht).1
          (static_quiet h hjt0 ht).2.1⟩
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr]
        exact ⟨(static_facts h hjt1).1, fun t ht ↦ hq4 _ (static_quiet h hjt1 ht).1
          (static_quiet h hjt1 ht).2.1⟩
      rcases List.mem_append.mp hr with hr | hr
      · -- The names: the slice, each name's bytes.
        rw [hrdx] at hr
        unfold namesRegions at hr
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
        rcases hr with hr | ⟨j, hj, hr⟩
        · rw [hr]
          by_cases hn0 : names.length = 0
          · rw [hn0]
            refine ⟨?_, fun t ht ↦ absurd ht (by omega)⟩
            unfold NoWrap
            have := (g 31).isLt
            omega
          · obtain ⟨hl, hf⟩ := hsl hn0
            have hlm := hn.2.1.2.2 _ hl
            refine ⟨?_, fun t ht ↦ hq4f _ (hf t (by omega)) (hn.2.1.1 _ hl t (by omega))⟩
            unfold NoWrap
            have := hlm.2.1
            unfold NoWrap at this
            simp only at this ⊢
            omega
        · rw [← hr]
          obtain ⟨hsz, -, hnw⟩ := hNA1 j hj
          refine ⟨by rw [hsz]; exact hnw, fun t ht ↦ ?_⟩
          have hx := hNR j hj t (by rw [hsz] at ht; exact ht)
          have hf0 : fieldOf s1.data.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 =
              fieldOf s.data.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 :=
            (hslA.shift (o := 16 * j) (m := 16) (by omega)).field (by omega)
          rw [hf0] at *
          obtain ⟨hf, hs, -⟩ := area_quiet h hx.1 hx.2
          exact hq4 _ hf hs
      · have hst := hpool r hr
        exact ⟨(static_facts h hst).1, fun t ht ↦ hq4 _ (static_quiet h hst ht).1
          (static_quiet h hst ht).2.1⟩
    · -- The post: `decode_hint` writes `out` and the slice, hands out the hint's blocks.
      intro m' ⟨hdf', σ', hrp, hng, hH, orc, r, hcons, hres⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ .inl ?_, hng, ?_⟩
      · rcases ha with ha | ha
        · refine ⟨(0, 24, 64), by simp, c.base, fsz + 8, hfr0, ?_⟩
          have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
            toNat_add_ofNat _ _ (by omega)
          rw [hrdi, inRange_iff (by omega), hx] at ha
          exact ⟨by simp only; omega, by simp only; omega⟩
        · refine ⟨(0, 392, 408), by simp, c.base, fsz + 8, hfr0, ?_⟩
          have hx : (c.base + BitVec.ofNat 64 392).toNat = c.base.toNat + 392 :=
            toNat_add_ofNat _ _ (by omega)
          rw [hr8, inRange_iff (by omega), hx] at ha
          exact ⟨by simp only; omega, by simp only; omega⟩
      · rw [hrdi] at hres
        rcases r with sv | ⟨hh, arms'⟩
        · obtain ⟨⟨hx, -⟩, hlive, -⟩ := hres
          have hn0 : dhNew (c.base + BitVec.ofNat 64 24) m' = [] := by
            simp only [dhNew, hx, ↓reduceIte]
          rw [hn0]
          exact ⟨by rw [hlive]; rfl, List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim⟩
        · obtain ⟨hst, -, -, hhand, hlive⟩ := hres
          have hRH : RHintAt m'.dmem (c.base + BitVec.ofNat 64 24) hh :=
            rhintAt_of_restrict hst fun b hb ↦ by
              have := (hhand b hb).2.1; unfold NoWrap at this; omega
          have hn0 : dhNew (c.base + BitVec.ofNat 64 24) m' =
              ProverAsm.Model.End.rhintBlocks m'.dmem (c.base + BitVec.ofNat 64 24) := by
            have := RHintAt.tag_lt hRH
            simp only [dhNew, show DecodeOp.u32At m'.dmem (c.base + BitVec.ofNat 64 24) 0 ≠ 2 ^ 32 - 1
              by omega, ↓reduceIte]
          rw [hn0]
          refine ⟨hlive, rhintBlocks_nodup _ _, fun b hb ↦ ⟨rhintBlocks_pos _ _ b hb, fun i hi ↦ ?_⟩⟩
          rcases ((hhand b hb).2.2 i hi).1 with h' | h' | h'
          · exact .inl h'
          · exact .inr h'
          · exact h'.elim
  · ------------------------------------------------------------------ `dh`'s facts
    obtain ⟨hdf', σ', hrp, hng, hH, orc, r, hcons, hres⟩ := hq
    have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    have hb0 : (hint.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
    have henv' : ∀ j, (sv σHint0_dh j).eval (hint.envAt c.k g s.data) = g j := fun j ↦ by
      unfold sv σHint0_dh
      by_cases e60 : j = 60
      · subst e60; rfl
      by_cases e61 : j = 61
      · subst e61; rfl
      by_cases e31 : j = 31
      · subst e31; rfl
      by_cases e62 : j = 62
      · subst e62; rfl
      by_cases e72 : j = 72
      · subst e72; rfl
      by_cases e73 : j = 73
      · subst e73; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have hsv : ∀ j, j ≠ 78 → j ≠ 79 → j ≠ 80 → j ≠ 81 → j ≠ 82 → j ≠ 42 → j ≠ 43 →
        gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2 j = g j := fun j a1 a2 a3 a4 a5 a6 a7 ↦ by
      rw [gC_sv rfl (by simp [dhM, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm])]
      exact henv' j
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      unfold fieldOf
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
    have g78 : (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2 78).toNat =
        fieldOf d2.dmem (c.base + BitVec.ofNat 64 24) 0 := by
      rw [gC_mem (q := (0, 24, 78)) rfl rfl, hb0, hwd 24 (by omega) (by omega)]
    have g42 : (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2 42).toNat =
        fieldOf d2.dmem (c.base + BitVec.ofNat 64 392) 0 := by
      rw [gC_mem (q := (0, 392, 42)) rfl rfl, hb0, hwd 392 (by omega) (by omega)]
    have g43 : (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2 43).toNat =
        fieldOf d2.dmem (c.base + BitVec.ofNat 64 392) 1 := by
      rw [gC_mem (q := (0, 400, 43)) rfl rfl, hb0, hwd 400 (by omega) (by omega)]
      unfold fieldOf
      rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
    -- The arm sizes' pointer at the call.
    have harm0 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 392) 0 = (g 42).toNat := by
      have e : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 392) 0 =
          wordOf s.data.dmem (c.base + BitVec.ofNat 64 (slot 384)) 8 := by
        unfold fieldOf
        rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact Shim.wordOf_congr fun i hi ↦ by
          simp only [ProverAsm.Model.End.Repr.addr_add]
          exact hsame _ (frame_not_ret h hrs hA.fixed (i := 392 + i) (by omega) (by omega))
      rw [e]
      exact frame_word (A := hint) rfl hA (X := 384) (j := 42) (by decide)
    -- What the call kept.
    have hblkS : ∀ b ∈ nameOpBlocks (lo g) ++ hintsBlocks s.data.dmem c.mapA ++
        listBlocks s.data.dmem (g 74).toNat (g 75).toNat acc.length,
        AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb i hi ↦ hblk b hb i hi id
    have hfrK : ∀ o, 8 ≤ o → o < fsz + 8 → (o < 24 ∨ 64 ≤ o) → (o < 392 ∨ 408 ≤ o) →
        d2.dmem.get? (c.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun o h8 ho h1 h2 ↦ hfr _
        (inFrame_of h (o := o) (n := 1) (by decide) (by omega) (by
          show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
          simp))
        (frame_not_lim h hrs hA.fixed (by decide) ho (by
          intro q hq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl <;> simp only <;> omega))
        (frame_not_lim h hrs hA.fixed (by decide) ho (by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq; simp only; omega))
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hfrK _ (by simp only [slot]; omega) (by simp only [slot, fsz]; omega)
        (by simp only [slot]; omega) (by simp only [slot]; omega)
    have hblkA : Agree s.data.dmem d2.dmem (nameOpBlocks (lo g) ++ hintsBlocks s.data.dmem c.mapA) :=
      fun b hb ↦ hblkS b (List.mem_append_left _ hb)
    have hbuf : AgreeAt s.data.dmem d2.dmem (BitVec.ofNat 64 (g 75).toNat) (40 * (g 74).toNat) := by
      by_cases hc : (g 74).toNat = 0
      · rw [hc]; exact fun i hi ↦ absurd hi (by omega)
      · refine hblkS (BitVec.ofNat 64 (g 75).toNat, 40 * (g 74).toNat) (List.mem_append_right _ ?_)
        unfold listBlocks vecBlock
        simp only [hc, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    have hL2 : listBlocks d2.dmem (g 74).toNat (g 75).toNat acc.length =
        listBlocks s.data.dmem (g 74).toNat (g 75).toNat acc.length :=
      listBlocks_congr hbody.1 hbuf
    have hbody2 : VecBody d2.dmem 40 8 (RHintAt d2.dmem) (g 74).toNat (g 75).toNat acc :=
      VecBody.frame hbody (fun _ ↦ hbuf) fun j hj hag' he ↦ RHintAt.frame hag' (fun b hb ↦
        hblkS b (List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩)))) he
    rw [hrdi] at hres
    rw [hrsi, hrec, recWords_eq h hb1 hkL, ← hcur] at hcons
    have h1 : 1 ≤ lists := hR.lists_pos hne
    refine ⟨o, names, prog, m, lists, arms, rest, acc, orc, r, ?_, hne, ?_, ?_, ?_, hlt, ?_, ?_,
      hlead, hcons, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
    · rw [hsv 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hR
    · rw [hsv 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h60
    · rw [hsv 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h62
    · rw [hsv 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h77
    · rw [hsv 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hsv 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h72
    · rw [hsv 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h73
    · rw [hsv 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h74
    · rw [hsv 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h76
    · rw [hsv 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h75
    · rw [hsv 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h75a
    · rw [hsv 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hsv 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hbody2
    · have hlo : ∀ j, 30 ≤ j → j < 42 →
          lo (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2) j = lo g j := fun j h30 h42' ↦ by
        rw [lo_lt (by omega), lo_lt (by omega)]
        exact hsv j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb2 : nameOpBlocks (lo (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) d2)) =
          nameOpBlocks (lo g) :=
        nameOpBlocks_eq (hlo 30 (by decide) (by decide)) (hlo 31 (by decide) (by decide))
          (hlo 33 (by decide) (by decide)) (hlo 34 (by decide) (by decide))
      have h74' := hsv 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h75' := hsv 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [h74', h75', hnb2]
      rcases r with sv | ⟨hh, arms'⟩
      · obtain ⟨⟨hx0, hx4⟩, -, hrf⟩ := hres
        have hn0 : dhNew (c.base + BitVec.ofNat 64 24) d2 = [] := by
          simp only [dhNew, hx0, ↓reduceIte]
        rw [hn0, List.append_nil] at hb2
        obtain ⟨hF2, hHB⟩ := FCore.frame hF h1 hblkA hhdr hb2
        refine .inl ⟨sv, rfl, fun he ↦ hrf he hNB, ?_, ?_, ?_, hF2.map.1⟩
        · rw [g78]; unfold fieldOf
          rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
            (word_u32s _ _).1, hx0]
        · rw [g78]; unfold fieldOf
          rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
            (word_u32s _ _).2, hx4]
        · rw [hHB, hL2]; exact hb2
      · obtain ⟨hst, hf1, hf0, hhand, -⟩ := hres
        have hRH : RHintAt d2.dmem (c.base + BitVec.ofNat 64 24) hh :=
          rhintAt_of_restrict hst fun b hb ↦ by
            have := (hhand b hb).2.1; unfold NoWrap at this; omega
        have htag := RHintAt.tag_lt hRH
        have hn0 : dhNew (c.base + BitVec.ofNat 64 24) d2 =
            ProverAsm.Model.End.rhintBlocks d2.dmem (c.base + BitVec.ofNat 64 24) := by
          simp only [dhNew, show DecodeOp.u32At d2.dmem (c.base + BitVec.ofNat 64 24) 0 ≠ 2 ^ 32 - 1
            by omega, ↓reduceIte]
        rw [hn0, List.append_assoc] at hb2
        obtain ⟨hF2, -⟩ := FCore.frame hF h1 hblkA hhdr hb2
        -- The arm sizes left.
        have hd := decodeHint_drop hcons
        have hle : arms'.length ≤ arms.length := by rw [hd, List.length_drop]; omega
        refine .inr ⟨hh, arms', rfl, ?_, hRH, ?_⟩
        · rw [g78]; unfold fieldOf
          rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
            (word_u32s _ _).1]
          exact htag
        · rw [hL2]
          refine FCore.setArms hlo hF2 ⟨?_, j0 + (arms.length - arms'.length), by omega, ?_, ?_⟩
          · rw [lo_lt (by decide), g43, ← hr8, hf1]
          · have e := congrArg (List.drop (arms.length - arms'.length)) hdrop
            rw [List.drop_drop] at e
            exact hd.trans e
          · rw [lo_lt (by decide), g42, ← hr8, hf0, hr8, harm0, h42]
            generalize hN : (2 : Nat) ^ 64 = N
            rw [Nat.mod_add_mod]
            congr 1
            ring

end

end

end ProverX64V3Clmul.Shim.StartK
