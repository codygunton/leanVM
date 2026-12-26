module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopPush
public import ProverAsm.Runtime.X64.GrowOneUsize
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name's `Stream` written, and room for its pops (697 to 715)

- `NmH.ok`: the name's bytes are an area of the entry;
- `str_words`: the five words a leaf writes in the slot;
- `str_write`: the state with one more stream, from those words;
- `At715`: one more stream, room for its pops;
- `c697_step`: to 715, by `pops`' `grow_one` when it is full.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (GrowOneSpecForAlloc GrowOnePreForAlloc minCap)
open ProverAsm.Runtime.X64.GrowOneUsize (usizeGrowOneSym)

@[expose] public section

/-- **At 715**: the new stream `en`, of the name `s`, after the others, and room for its pops. -/
def At715 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl0 : List Region)
    (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (ss : List StrE) (ps : List Nat)
    (tm : String → Option Nat) (we : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ (h : StrHdr) (g : Nat → BitVec 64) (en : StrE), en.1 = s ∧ EntOk c we s en.2.1 en.2.2 ∧
    MidOk c bl0 M0 h (ss ++ [en]).length ps.length tm ∧ ps.length < h.p.cap.toNat ∧
    AtMid k c D c715 g0 g1 bl0 M0 e p s v h (ss ++ [en]) ps g st

end

public section

section
variable [Kraken.Labels] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d : MachineData} {d' : DataMem} {nP : Nat} {en : StrE}

omit [Kraken.Labels] in
/-- **The name's bytes** are an area of the entry. -/
theorem NmH.ok {bl : List Region} {M : DataMem → Prop} {X : Region} {o : Nat} {e p : BitVec 64} {s : String}
    (H : NmH c bl M X o e p s) : NameOk c p s := by
  refine ⟨?_, H.lt, H.area⟩
  by_cases h0 : 0 < s.utf8ByteSize
  · exact (H.area h0).2.1
  · unfold NoWrap
    have := p.isLt
    omega

/-- **One more stream in memory**: the slot's words there, every other held byte kept. -/
theorem str_write (he : Entry c) (hO : MidOk c bl0 M0 h ss.length ps.length tm) (hlt : ss.length < h.s.cap.toNat)
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d) (hM : StrM c M0 h ss ps d.dmem)
    (hkeep : ∀ a, Held c (h.blocks ++ bl0) a → ¬ InRange (h.s.ptr + BitVec.ofNat 64 (40 * ss.length)) 40 a →
      d'.get? a = d.dmem.get? a)
    (hnew : (M0 d' → ∃ q, StrRefP d' (h.s.ptr + BitVec.ofNat 64 (40 * ss.length)) q en.1 ∧ NameOk c q en.1) ∧
      WordAt d' (h.s.ptr + BitVec.ofNat 64 (40 * ss.length + 16)) 8 en.2.1.toNat ∧
      (en.2.1 ≠ 0 → WordAt d' (h.s.ptr + BitVec.ofNat 64 (40 * ss.length + 24)) 8 en.2.2) ∧
      WordAt d' (h.s.ptr + BitVec.ofNat 64 (40 * ss.length + 32)) 8 0) : StrM c M0 h (ss ++ [en]) ps d' := by
  obtain ⟨hX, hle⟩ := str_slot (bl0 := bl0) hlt
  have hnw := (hrt.handed _ hX).2.1
  have hnd := (perm_s (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
  have hXs : (h.s.ptr, 40 * h.s.cap.toNat) ∈ h.s.block 40 := by
    rw [vec_block (n := h.s.cap.toNat) (by omega) (Nat.le_refl _)]
    exact List.mem_singleton_self _
  -- the other blocks and the areas
  have hoff : ∀ a, Held c (h.p.block 8 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0)) a → d'.get? a = d.dmem.get? a :=
    fun a ha ↦ hkeep a
      (ha.mono fun _ hY ↦ (perm_s (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hY))
      fun hin ↦ held_off_blk he hrt hX
        (fun _ hY ↦ (perm_s (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hY))
        (fun hY ↦ (List.nodup_append.mp hnd).2.2 _ hXs _ hY rfl) ha (slot_sub hle hin)
  have hM0 := hO.held _ _ (fun a ha ↦ hoff a (ha.mono fun _ hY ↦
    List.mem_append_right _ (List.mem_append_right _ hY))) hM.1
  -- the streams before
  have hs : StrsAt c d' h.s.ptr ss := strs_move hM.2.str (fun i hi ↦
      hkeep _ (.inl ⟨_, hX, ProverX64V3Clmul.Hints.inRange_off0 (by show i < 40 * h.s.cap.toNat; omega)⟩)
        (slot_off hnw hle (by omega) (.inl hi)))
    fun b n hb i hi ↦ hoff _ (held_area hb i hi)
  exact ⟨hM0, strs_push hs ⟨hnew.1 hM0, hnew.2⟩,
    (pops_held hO.pLe).mono (fun _ hY ↦ List.mem_append_left _ hY) _ _ hoff hM.2.pop,
    (tab_held hO.rep (fun h0 ↦ absurd h0 hO.mask) hO.key).mono
      (fun _ hY ↦ List.mem_append_right _ (List.mem_append_left _ hY)) _ _ hoff hM.2.tab⟩

/-- The state's facts with one more stream. -/
theorem MidOk.push (hO : MidOk c bl0 M0 h ss.length nP tm) (hlt : ss.length < h.s.cap.toNat)
    (h32 : ss.length + 1 < 2 ^ 32) : MidOk c bl0 M0 h (ss ++ [en]).length nP tm :=
  have e : (ss ++ [en]).length = ss.length + 1 := by rw [List.length_append, List.length_singleton]
  { hO with
    sLe := by rw [e]; exact hlt
    s32 := by rw [e]; exact h32 }

end

variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64}
  {st st' : MachineState} {X : Region} {o : Nat} {e p : BitVec 64} {s : String} {v : Nat}
  {we : Nat → BitVec 64 × Nat}

/-- **The slot's five words**, as either leaf of 697 writes them. -/
theorem str_words {S : SState} {b : BitVec 64} (hm : Match (c697.envAt k g st.data) S st'.data) (hb : g 140 = b)
    (hw : ∀ i < 40, findWrite 12 i S.mem =
      some ([.var 96, .var 94, .var 139, .var 138, .lit 0].getD (i / 8) (.lit 0), i % 8)) :
    ∀ q < 5, WordAt st'.data.dmem (b + BitVec.ofNat 64 (8 * q)) 8
      (([g 96, g 94, g 139, g 138, 0].getD q 0).toNat) := fun q hq ↦
  wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
    have hr : (c697.envAt k g st.data).regions[12]? = some (b, 40) := by
      rw [← hb]
      rfl
    rw [addr_add, hm.mem 12 _ 40 hr _ (by omega), memByte, hw _ (by omega), show (8 * q + i) / 8 = q by omega,
      show (8 * q + i) % 8 = i by omega]
    simp only [Sym.byteOf]
    rw [Nat.pow_mul]
    interval_cases q <;> rfl

/-- **697's step**: the stream written; to 715, or, for full `pops`, to `grow_one`'s return there. -/
theorem c697_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hgp : GrowOneSpecForAlloc usizeGrowOneSym 8 8 c.rt c.S) (H : NmH c bl0 M0 X o e p s) (h32 : ss.length + 1 < 2 ^ 32)
    (hA : At697 k c D g0 g1 bl0 M0 e p s v ss ps tm we st) :
    Eventually (step1 Host.exe) (fun st' ↦ At715 k c D g0 g1 bl0 M0 e p s v ss ps tm we st' ∨ AtAllocFailure st')
      st := by
  obtain ⟨h, g, hO, hlt, hen, h140, hN⟩ := hA
  have hP := hN.at'.p
  have hA := hN.at'
  have hrs : c697.rs = baseRs ++ [(52, 32), (156, 16), (140, 40)] := rfl
  obtain ⟨k0, k1⟩ := ok_c697
  obtain ⟨m0, m1⟩ := str_mem
  obtain ⟨hrsp, hrdi, -⟩ := call_c697_1
  have hs32 := hO.s32
  have hp32 := hO.p32
  let en : StrE := (s, g 139, (g 138).toNat)
  have hO2 : MidOk c bl0 M0 h (ss ++ [en]).length ps.length tm := hO.push hlt h32
  have hlen : (ss ++ [en]).length = ss.length + 1 := by rw [List.length_append, List.length_singleton]
  obtain ⟨σ', hrt⟩ := hP.rt
  obtain ⟨hX, hle⟩ := str_slot (bl0 := bl0) hlt
  have hr12 : (c697.envAt k g st.data).regions[12]? = some (g 140, 40) := rfl
  have hslot := slot_heap hrt hX (o := 40 * ss.length) (n := 40) hle (by decide)
  have hwl : WinIn (c697.envAt k g st.data) (h.blocks ++ bl0) [(12, 0, 40)] := fun q hq b sz hb ↦ by
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hb))
    exact ⟨Nat.le_refl _, _, hX, 40 * ss.length, h140, hle⟩
  have hlr : ∀ a, InLim (c697.envAt k g st.data) [(12, 0, 40)] a →
      InRange (h.s.ptr + BitVec.ofNat 64 (40 * ss.length)) 40 a := fun a ha ↦ by
    have := lim_range hr12 (by rw [h140]; exact hslot.1) ha
    rwa [h140] at this
  -- the memory after either leaf
  have mem : ∀ {st1 : MachineState} {S : SState}, Match (c697.envAt k g st.data) S st1.data →
      (∀ i < 40, findWrite 12 i S.mem =
        some ([.var 96, .var 94, .var 139, .var 138, .lit 0].getD (i / 8) (.lit 0), i % 8)) →
      (∀ a, Held c (h.blocks ++ bl0) a → ¬ InLim (c697.envAt k g st.data) [(12, 0, 40)] a →
        st1.data.dmem.get? a = st.data.dmem.get? a) → StrM c M0 h (ss ++ [en]) ps st1.data.dmem :=
    fun {st1 S} hm hw hkeep ↦ by
      have w := str_words hm h140 hw
      have w0 := w 0 (by decide)
      have w1 := w 1 (by decide)
      have w2 := w 2 (by decide)
      have w3 := w 3 (by decide)
      have w4 := w 4 (by decide)
      rw [addr_add] at w0 w1 w2 w3 w4
      refine str_write he hO hlt hrt hP.mem (fun a ha hn ↦ hkeep a ha fun h ↦ hn (hlr a h))
        ⟨fun hM0 ↦ ⟨p, ⟨?_, ?_, (H.ref _ hM0).2.2⟩, H.ok⟩, w2, fun _ ↦ w3, w4⟩
      · have h1 : (g 96).toNat = p.toNat := by rw [hN.new.ptr]
        exact h1 ▸ w0
      · have h1 : (g 94).toNat = s.utf8ByteSize := by
          rw [hN.new.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans H.lt (by decide))]
        rw [addr_add]
        exact h1 ▸ w1
  have hf := full_eval (E := c697.envAt k g st.data) hN.mid.g61 hN.mid.g59 (by omega)
  have g58' : ∀ {E : Env}, E.vars 58 = g 58 → (Sym.bin .add .W64 (.var 58) (.lit 1)).eval E =
      BitVec.ofNat 64 (ss ++ [en]).length := fun hE ↦ by
    show BinOp.apply .add .W64 (Env.vars _ 58) (BitVec.ofNat 64 1) = _
    rw [hE, hN.mid.g58, hlen]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  refine At2.walk hp hA wk697 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- room for the pops
    have hc1 : (!decide (ps.length = h.p.cap.toNat)) = true := (congrArg (!·) hf).symm.trans hc.1
    have hne : ps.length ≠ h.p.cap.toNat := by simpa using hc1
    have hple := hO.pLe
    have hoff : ∀ j, j ≠ 58 → gOf σSt (c697.envAt k g st.data) j = g j := fun j hj ↦ gOf_off (by
      rw [σSt, List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
      rfl)
    have hB := edge_W he (A := c697) (B := c715) (mA := [(140, 40)]) (mB := []) rfl rfl rfl rfl rfl rfl (σ := σSt)
      (by decide) k0 hA hP hm hpc hwl (M' := StrM c M0 h (ss ++ [en]) ps) (fun hk ↦ mem hm m0 hk)
      (fun _ _ ↦ fresh2_none (by decide)) fun q hq ↦ by cases hq
    exact .done _ (.inl ⟨h, _, en, rfl, hen, hO2, by omega, hN.new.of fun i _ hi ↦ hoff i (by omega),
      { g56 := (hoff 56 (by decide)).trans hN.mid.g56
        g57 := (hoff 57 (by decide)).trans hN.mid.g57
        g58 := (gOf_at (x := .bin .add .W64 (.var 58) (.lit 1)) rfl).trans (g58' rfl)
        g59 := (hoff 59 (by decide)).trans hN.mid.g59
        g60 := (hoff 60 (by decide)).trans hN.mid.g60
        g61 := (hoff 61 (by decide)).trans hN.mid.g61
        g62 := (hoff 62 (by decide)).trans hN.mid.g62
        g63 := (hoff 63 (by decide)).trans hN.mid.g63
        g64 := (hoff 64 (by decide)).trans hN.mid.g64
        g65 := (hoff 65 (by decide)).trans hN.mid.g65 }, hB⟩)
  · -- `pops`' `grow_one`
    have hc1 : (!decide (ps.length = h.p.cap.toNat)) = false := (congrArg (!·) hf).symm.trans hc.1
    have hfull : ps.length = h.p.cap.toNat := by simpa using hc1
    have hkm : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hr0 := region0 hrs hA
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show (c697.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨hrt1, hkeep⟩ := leaf_W he hrs hA hrt hm (callOk2_within k1) hwl
    have hM1 := mem hm m1 hkeep
    have hrt2 := rtNow_mem hrt1 fun b ↦ (perm_p (h := h) (bl0 := bl0)).symm.mem_iff
    have hnd2 := (perm_p (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
    have hdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 600 := (hm.regs .rdi _ hrdi).trans (eval_ptr hr0 600)
    have heap : ∀ a, InLim (c697.envAt k g st.data) [(12, 0, 40)] a → c.fr.Heapish a := fun a ha ↦ by
      obtain ⟨Y, hY, i, hi, rfl⟩ := win_byte hwl ha
      exact hrt.heapish hY i hi
    have fword : ∀ {o j : Nat}, 112 ≤ o → o + 8 ≤ frameSize → (⟨0, o, 8, .var j⟩ : Write) ∈ c697.words →
        WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (g j).toNat := fun ho ho' hw ↦
      frame_known he hrs hA hm grow_writes.2.2.2 (t := 112)
        (fun a h ↦ (inLim_append (l1 := [(0, 0, 112)]).mp h).imp (fun h ↦ lim8 hrs hA a h (by decide)) (heap a))
        ho ho' hw
    have w0 := fword (o := 600) (j := 59) (by decide) (by decide) (by decide +kernel)
    have w8 := fword (o := 608) (j := 60) (by decide) (by decide) (by decide +kernel)
    rw [hN.mid.g59] at w0
    rw [hN.mid.g60] at w8
    have hpre := grow_pre (size := 8) (align := 8) (o := 600) he hrt2 hrsp1 hkm (hm.df.trans hP.df) hdi (by decide)
      (by decide) w0 w8 hO.pLt (by rw [← hfull, show minCap 8 = 4 from rfl]; omega)
    refine (hdr_call (o := 600) (n := 16) he hl (A := c697) (B := c715) (mA := [(140, 40)]) rfl rfl rfl rfl rfl rfl
      rfl rfl (σ := σSt) (resM := popRes) (by decide) (by decide) (by decide) k1
      (P' := fun g' d ↦ ∃ h' : StrHdr, MidOk c bl0 M0 h' (ss ++ [en]).length ps.length tm ∧
        ps.length < h'.p.cap.toNat ∧ NewG g1 e p s v g' ∧ MidG h' (ss ++ [en]).length ps.length g' ∧
        PAft c g0 (h'.blocks ++ bl0) (StrM c M0 h' (ss ++ [en]) ps) g' d)
      hA (fun a h ↦ (inLim_append.mp h).imp id fun h ↦ (heap a h).elim (fun h ↦ .inl (.inl h)) .inr) hm hpc hrsp1
      (old := h.p.block 8) (fun _ hb ↦ List.mem_append_left _ hb) hrt2 (fun r b sz h12 hr' i hi ↦ ?_)
      (Stp := AtAllocFailure)
      (Qc := fun m m' ↦ ProverAsm.Statement.RawVec.GrowOnePostFor 8 8 c.rt c.S σ' h.p m m' ∧ HoleKept m m')
      (hgp σ' h.p) hpre fun d2 hq ↦ ?_).mono fun st2 h2 ↦ h2.imp_left fun ⟨g', hB⟩ ↦ by
        obtain ⟨h', a1, a2, a3, a4, a5⟩ := hB.p
        exact ⟨h', g', en, rfl, hen, a1, a2, a3, a4, { hB with p := a5 }⟩
    · -- the stream's slot against the callee
      have hr13 : r < 13 := by
        by_contra hc'
        have h' : (c697.regions g)[r]? = some (b, sz) := hr'
        rw [Cut.regions_get, List.getElem?_eq_none (show c697.rs.length ≤ r by show 13 ≤ r; omega)] at h'
        cases h'
      obtain rfl : r = 12 := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hr'))
      rw [h140, addr_add]
      have hin : 40 * ss.length + i < 40 * h.s.cap.toNat := by omega
      refine ⟨(hrt1.safe hX hin).1, fun h ↦ he.ok.not_scratchRet_of_heapish (hrt1.heapish hX _ hin)
        (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h)), fun ⟨Y, hY, hin'⟩ ↦ ?_⟩
      have hY' : Y ∈ h.blocks ++ bl0 := mem_p hY
      refine Apart.not_inRange (rtNow_apart hrt1 hX hY' fun e' ↦ ?_) (hrt1.handed _ hX).2.1
        (hrt1.handed Y hY').2.1 hin hin'
      have hnd := (perm_s (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
      refine (List.nodup_append.mp hnd).2.2 (h.s.ptr, 40 * h.s.cap.toNat) ?_ Y (List.mem_append_left _ hY) e'
      rw [vec_block (n := h.s.cap.toNat) (by omega) (Nat.le_refl _)]
      exact List.mem_singleton_self _
    · obtain ⟨hdf2, hpost, x', hG⟩ := grow_post (o := 600) he hrt2 hnd2 hrsp1 hkm hdi (by decide) hq
      obtain ⟨hO', hM', hrt'⟩ := grown_p hO2 hM1 hG
      have hgk : ∀ j, j ≠ 58 → j < 59 ∨ 60 < j → gC σSt [] popRes (c697.envAt k g st.data) d2 j = g j :=
        fun j h58 hj ↦ (gC_gok σSt [] popRes (c697.envAt k g st.data) d2 j (by
          simp only [exOf, popRes, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem,
            decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
          omega)).trans (gOf_off (by
            rw [σSt, List.lookup_cons, beq_eq_false_iff_ne.mpr h58]
            rfl))
      have hb0 : (c697.envAt k g st.data).base 0 = c.fr.base := Env.base_eq hr0
      have hgw : ∀ {j o : Nat} {x : BitVec 64}, gC σSt [] popRes (c697.envAt k g st.data) d2 j =
          word d2.dmem ((c697.envAt k g st.data).base 0 + BitVec.ofNat 64 o) →
          WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x.toNat →
          gC σSt [] popRes (c697.envAt k g st.data) d2 j = x := fun e hw ↦ by
        rw [e, hb0, ProverAsm.Runtime.word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨hpost, { h with p := x' }, hO', hfull ▸ hG.more, hN.new.of fun i _ hi ↦ hgk i (by omega) (by omega),
        { g56 := (hgk 56 (by decide) (by decide)).trans hN.mid.g56
          g57 := (hgk 57 (by decide) (by decide)).trans hN.mid.g57
          g58 := g58' (E := c697.envAt k g st.data) rfl
          g59 := hgw (o := 600) rfl hG.w0
          g60 := hgw (o := 608) rfl hG.w8
          g61 := (hgk 61 (by decide) (by decide)).trans hN.mid.g61
          g62 := (hgk 62 (by decide) (by decide)).trans hN.mid.g62
          g63 := (hgk 63 (by decide) (by decide)).trans hN.mid.g63
          g64 := (hgk 64 (by decide) (by decide)).trans hN.mid.g64
          g65 := (hgk 65 (by decide) (by decide)).trans hN.mid.g65 },
        { df := hdf2
          ghosts := fun j hj ↦ (hgk j (by omega) (by omega)).trans (hP.ghosts j hj)
          rt := hrt'
          mem := hM' }⟩

#guard_axioms c697_step

end

end ProverX64V3Clmul.Execute.ExecOnce
