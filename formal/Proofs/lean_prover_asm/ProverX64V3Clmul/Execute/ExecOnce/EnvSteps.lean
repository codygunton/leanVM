module

public import ProverX64V3Clmul.Execute.ExecOnce.MemPutSteps
public import ProverX64V3Clmul.Execute.ExecOnce.Walks7
import all ProverX64V3Clmul.Execute.ExecOnce.Walks7
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
import ProverX64V3Clmul.Execute.ExecOnce.PostKit
import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `DBG_PROF`'s lookup, from its call (1192) to 1216

- `EnvLookupP`: the lookup as `execute_once` needs it, a named interface: `Err(NotPresent)`, whatever the state of the
  runtime. Its proof is not here (`EnvVarDbgProfSpec`'s, with the key and the GOT slots of `getenv` and `strlen`);
- `env_call`: the call, to 1193: the result's words are the ghosts 171 and 172;
- `env_tag`, `env_niche`: the profile's leaves and the `free` of a `NotUnicode` value are dead;
- `env_run`: 1153 to 1216 with the `segments` flag (ghost 175), the `Mem` and the blocks kept.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- `std::env::var::inner`. -/
def envInnerLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std3env3var5inner"

/-- The key `DBG_PROF`. -/
def profKeyLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.456"

/-- **The state at the lookup's call**: in the frame, the runtime with the blocks `bl` at `σ'`; the result at `216`, the
key and its length; the entry's areas as at the entry. -/
structure EnvCallPre [Kraken.Labels] (c : Call) (σ' : RtState) (bl : List Region) (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' bl d
  rsp : rspOf d = c.fr.base
  kept : c.fr.Keeps d
  df : d.df = false
  rdi : reg d .rdi = c.fr.base + 216#64
  rsi : reg d .rsi = addrOf profKeyLabel
  rdx : (reg d .rdx).toNat = 8
  areas : ∀ a n, c.fr.Area a n → ∀ i < n, d.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i)

/-- **What the lookup leaves**: `Err(VarError::NotPresent)`, the words `1` and `2 ^ 64 - 1`; the live blocks the same,
nothing given to the runtime. -/
structure EnvCallPost [Kraken.Labels] (c : Call) (σ' : RtState) (d d' : MachineData) : Prop where
  df : d'.df = false
  rt : ∃ σ'', RtPost c.rt c.S σ' σ'' (InRange (c.fr.base + 216#64) 32) d d' ∧ NoGift σ' σ'' d ∧ σ''.live = σ'.live ∧
    HoleKept d d'
  tag : WordAt d'.dmem (c.fr.base + 216#64) 8 1
  niche : WordAt d'.dmem (c.fr.base + 224#64) 8 (2 ^ 64 - 1)

/-- **The lookup of `DBG_PROF`**, a named interface. -/
def EnvLookupP [Host] (c : Call) : Prop :=
  ∀ σ' bl, Spec (Kraken.label! envInnerLabel) (EnvCallPre c σ' bl) (EnvCallPost c σ')

/-- **The stack argument `segments`**: the byte above the return address, an area of the entry apart
from the result and the `Vec`. -/
structure SegArg [Kraken.Labels] (c : Call) (seg : Bool) : Prop where
  word : WordAt c.m0.dmem (rspOf c.m0 + 8#64) 1 seg.toNat
  area : c.fr.Area (rspOf c.m0 + 8#64) 1
  res : Apart (rspOf c.m0 + 8#64) 1 c.res 296
  vec : Apart (rspOf c.m0 + 8#64) 1 c.vec 24

end

public section

/-! ## The dead leaves -/

/-- The profile's leaves (1291, 1305) are dead: the lookup's tag is `1`. -/
theorem dead_tag [Host] {E : Env} (h : (E.vars 171).toNat = 1) (hc : tagZero.eval E = true) :
    False := by
  rw [show tagZero.eval E = decide (E.vars 171 = 0#64) from zE, decide_eq_true_eq] at hc
  rw [hc] at h
  exact absurd h (by decide)

/-- The `jle` at 1212 is taken (1213 is dead): the lookup's second word `2 ^ 64 - 1` has its sign set. -/
theorem dead_niche [Kraken.Labels] {E : Env} (h : (E.vars 172).toNat = 2 ^ 64 - 1) :
    nicheLe.eval E = true := by
  have hm : (E.vars 172).msb = true := by
    rw [BitVec.msb_eq_decide, h]
    decide
  simp only [nicheLe, SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hm]
  rfl

/-- The leaves write the frame off the `Mem`. -/
theorem ok_env :
    writesWithin wv1153.S0 (limF ++ []) = true ∧
    (edgeOk2 σArg c1193 c1202 12 wv1193.S1 (lim0 ++ []) = true ∧ writesWithin wv1193.S1 (limF ++ []) = true) ∧
    edgeOk2 σFlag c1202 c1216 12 wv1202.S1 (lim0 ++ []) = true ∧ writesWithin wv1202.S1 (limF ++ []) = true := by
  decide +kernel

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {u : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64}
  {n used : Nat} {cells : Nat → Cell}

/-- **The flag's window** (`c1202`'s region 12) is new: the stack argument's byte, read-only. -/
theorem fresh_arg (he : Entry c) {seg : Bool} (hs : SegArg c seg) {g' : Nat → BitVec 64}
    (h17 : g' 17 = c.fr.base) (hrdi : g' Reg64.rdi.idx = c.res) (hr9 : g' Reg64.r9.idx = c.vec)
    (h174 : g' 174 = rspOf c.m0 + 8#64) {d : MachineData} (hk : c.fr.Keeps d) :
    Fresh2 c.m0 d c.fr.Out c1202 g' 12 := by
  have hcl := he.ok.clean_of_area hs.area
  have hlen : ∀ r b n, (c1202.regions g')[r]? = some (b, n) → r < 13 := fun r b n h ↦ by
    rw [Cut.regions_get] at h
    by_contra hc
    rw [List.getElem?_eq_none (show c1202.rs.length ≤ r by
      rw [show c1202.rs.length = 13 from rfl]
      omega)] at h
    cases h
  intro r hr b n hb
  obtain rfl : r = 12 := by have := hlen r b n hb; omega
  have hb' : some (g' 174, 1) = some (b, n) := hb
  rw [Option.some.injEq, Prod.mk.injEq, h174] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨hcl.mapped hk, hcl.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ ↦ hcl.2.2,
    fun h ↦ by simp [c1202] at h⟩
  have hr2 : r2 ∉ c1202.ro := hro2.resolve_left fun h ↦ h (by decide)
  have hlt := hlen r2 b2 n2 hb2
  match r2, hlt, hb2 with
  | 0, _, hb2 =>
    have hb2' : some (g' 17, frameSize + 8) = some (b2, n2) := hb2
    rw [Option.some.injEq, Prod.mk.injEq, h17] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact Apart.symm' (he.ok.area_frame hs.area)
  | 1, _, hb2 =>
    have hb2' : some (g' Reg64.rdi.idx, 296) = some (b2, n2) := hb2
    rw [Option.some.injEq, Prod.mk.injEq, hrdi] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact hs.res
  | 4, _, hb2 =>
    have hb2' : some (g' Reg64.r9.idx, 24) = some (b2, n2) := hb2
    rw [Option.some.injEq, Prod.mk.injEq, hr9] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact hs.vec
  | 2, _, _ => exact absurd (by decide) hr2
  | 3, _, _ => exact absurd (by decide) hr2
  | 5, _, _ => exact absurd (by decide) hr2
  | 6, _, _ => exact absurd (by decide) hr2
  | 7, _, _ => exact absurd (by decide) hr2
  | 8, _, _ => exact absurd (by decide) hr2
  | 9, _, _ => exact absurd (by decide) hr2
  | 10, _, _ => exact absurd (by decide) hr2
  | 11, _, _ => exact absurd (by decide) hr2
  | 12, _, _ => exact absurd rfl hne
  | n + 13, h, _ => exact absurd h (by omega)

/-- **`std::env::var::inner("DBG_PROF")`** (1153 to 1193). -/
theorem env_call (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (henv : EnvLookupP c)
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) (hM : HeldM c bl M)
    (hA : AtD k c D c1153 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j < 171, g' j = g j) ∧ (g' 171).toNat = 1 ∧
      (g' 172).toNat = 2 ^ 64 - 1 ∧ AtD k c D c1193 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  obtain ⟨hok, -, -⟩ := ok_c1153
  obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := call_c1153
  have hrs : c1153.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hMb : HeldM c (memBlk pt pg n h u ++ bl) M := hM.mono fun X hX ↦ List.mem_append_right _ hX
  refine At2.walk hp hA wv1153 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hW := callOk2_within hok
  obtain ⟨σ', hrt⟩ := hP.rt
  have hreg0 := region0 hrs hA
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have at0 : ∀ {r : Reg64} {n : Nat}, wv1153.S0.reg r = some (.ptr 0 n) →
      reg st1.data r = c.fr.base + BitVec.ofNat 64 n := fun {r n} hr ↦ by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (c1153.envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq hreg0, BitVec.ofInt_natCast]
  have hrsp1 : rspOf st1.data = c.fr.base := (at0 (n := 0) hrsp).trans (BitVec.add_zero _)
  have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
  have hmem1 : M st1.data.dmem := hMb _ _ (fun _ hh ↦ held_leaf he hrs hA hm hW hrt hh) hP.mem
  have hs1 : MemS c u h pt pg n used cells st1.data.dmem :=
    hP.s.same (frame_same (wl := []) he hrs hA hP.toPAft hm ok_env.1 fun q hq ↦ by cases hq) fun X hX a ha ↦
      held_leaf he hrs hA hm hW hrt (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
  have hpre : EnvCallPre c σ' (memBlk pt pg n h u ++ bl) st1.data :=
    { rt := hrt1
      rsp := hrsp1
      kept := hkm
      df := hm.df.trans hP.df
      rdi := at0 (n := 216) hrdi
      rsi := hm.regs .rsi _ hrsi
      rdx := by
        rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
        rfl
      areas := fun a n ha i hi ↦ (held_leaf he hrs hA hm hW hrt (held_area ha i hi)).trans
        (area_sameD he hrs rfl hA ha hi (hD a n ha i hi)) }
  refine (hdr_call (o := 216) (n := 32) (old := []) (Stp := fun _ ↦ False) he hl (A := c1153) (B := c1193) (mA := [])
    rfl rfl rfl rfl rfl rfl rfl rfl (σ := []) (resM := envRes) (by decide) (by decide) (by decide) hok
    (P' := fun g' d ↦ (∀ j < 171, g' j = g j) ∧ (g' 171).toNat = 1 ∧ (g' 172).toNat = 2 ^ 64 - 1 ∧
      PMem c g0 bl M u h pt pg n used cells g' d)
    hA (fun a h ↦ .inl h) hm hpc hrsp1 (fun _ hb ↦ (by cases hb)) hrt1 (fun r b sz h12 hr ↦ ?_)
    (fun m hm ↦ (henv σ' (memBlk pt pg n h u ++ bl) m hm).mono fun _ h ↦ .inl h) hpre
    fun d2 hq ↦ ?_).mono fun st' hh ↦ ?_
  · have hr' : (c1153.regions g)[r]? = some (b, sz) := hr
    rw [Cut.regions_get, List.getElem?_eq_none (show c1153.rs.length ≤ r from h12)] at hr'
    cases hr'
  · obtain ⟨hdf2, ⟨σ'', hpost, hng, hlive, hh⟩, w1, w2⟩ := hq
    obtain ⟨a1, a2, a3, a4⟩ := win_safe he hrt1 hrsp1 hkm (o := 216) (n := 32) (by decide) (by decide) (by decide)
    refine ⟨⟨σ'', hpost.1.imp_right fun hk a ha ↦ hk a fun h ↦ ha (.inl (h.elim id False.elim)), hpost.2.1, hpost.2.2.1,
      hpost.2.2.2.1.mono fun a h ↦ h.imp_right (Or.imp_right (Or.imp_left .inl)),
      fun a h ↦ (hpost.2.2.2.2.1 a h).imp_right (Or.imp_right .inl), hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩, ?_⟩
    have hgk : ∀ j < 171, gC [] [] envRes (c1153.envAt k g st.data) d2 j = g j := fun j hj ↦
      gC_gok [] [] envRes (c1153.envAt k g st.data) d2 j (by
        simp only [exOf, envRes, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem,
          decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
        omega)
    have hw : ∀ {o v : Nat}, v < 2 ^ 64 → WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 v →
        (word d2.dmem ((c1153.envAt k g st.data).base 0 + BitVec.ofNat 64 o)).toNat = v := fun hv hw ↦ by
      rw [Env.base_eq hreg0, ProverAsm.Runtime.word_of_wordAt hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    refine ⟨hgk, hw (o := 216) (by decide) w1, hw (o := 224) (by decide) w2, ?_⟩
    have hfr : FrSame c st1.data.dmem d2.dmem := fun j h1 h2 ↦ by
      obtain ⟨-, b2, -, b4⟩ := win_safe he hrt1 hrsp1 hkm (o := j) (n := 1) (by omega) (by decide)
        (by show j + 1 ≤ 2896 + 8; omega)
      have hin : InRange (c.fr.base + BitVec.ofNat 64 j) 1 (c.fr.base + BitVec.ofNat 64 j) := by
        have := ProverX64V3Clmul.Hints.inRange_off0 (b := c.fr.base + BitVec.ofNat 64 j) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      refine hpost.2.2.2.1 _ ?_
      rintro (h | h | h | h)
      · exact (b4 _ hin).1 h
      · exact (b4 _ hin).2 (scratchRet_of_scratch' h)
      · obtain ⟨i, hi1, hi2, e⟩ := win_frame h
        have := ofNat_eq (by omega) (by omega) ((BitVec.add_right_inj _).mp e)
        omega
      · have := b2 0 (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Option.isNone_iff_eq_none.mp h] at this
        cases this
    have hkeep : ∀ a, Held c (memBlk pt pg n h u ++ bl) a → d2.dmem.get? a = st1.data.dmem.get? a := fun a ha ↦
      held_gift he hrt1 hrsp1 hkm (o := 216) (n := 32) (by decide) hpost ha
    exact
      { df := hdf2
        ghosts := fun j hj ↦ (hgk j (by omega)).trans (hP.ghosts j hj)
        rt := ⟨σ'', RtNow.fresh he.ok hrt1 hkm (eb := []) hpost (fun q hq hown ↦ (hng q hown).elim (a4 q hq).1
            fun hn ↦ by
            obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hq
            have := a2 i hi
            rw [Option.isNone_iff_eq_none.mp hn] at this
            cases this)
          (fun b ↦ by rw [hlive]; simp) (fun b hb ↦ by cases hb) hh⟩
        mem := hMb _ _ hkeep hmem1
        s := hs1.same hfr fun X hX a ha ↦ hkeep a (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
        nd := hP.nd
        ptCap := hP.ptCap
        ptForm := hP.ptForm }
  · rcases hh with ⟨g', hB⟩ | hh
    · obtain ⟨h1, h2, h3, h4⟩ := hB.p
      exact ⟨g', h1, h2, h3, { hB with p := h4 }⟩
    · exact hh.elim

/-- **The tag's test** (1193 to 1202): the profile's leaf (1291) is dead. -/
theorem env_tag (hp : Placed code k) (he : Entry c) {seg : Bool} (hs : SegArg c seg) (hM : HeldM c bl M)
    (h171 : (g 171).toNat = 1) (hA : AtD k c D c1193 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j < 173, g' j = g j) ∧
      AtD k c D c1202 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  have hfx := hA.fixed
  refine At2.walk hp hA wv1193 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (dead_tag (E := c1193.envAt k g st.data) h171 hc.1).elim, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hg : ∀ j < 173, gOf σArg (c1193.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 173) (by simp [σArg]) hj
  have h17 : g 17 = c.fr.base := hfx.base_eq.trans rfl
  have hb0 : (c1193.envAt k g st.data).base 0 = g 17 := (env_bases (more := []) rfl g st.data).1
  have h174 : gOf σArg (c1193.envAt k g st.data) 174 = rspOf c.m0 + 8#64 := by
    show (c1193.envAt k g st.data).base 0 + BitVec.ofInt 64 2904 = _
    rw [hb0, h17]
    show rspOf c.m0 - BitVec.ofNat 64 frameSize + BitVec.ofInt 64 2904 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine .done _ ⟨_, hg, keep_edge he (A := c1193) (B := c1202) (mA := []) (mB := [(174, 1)]) rfl rfl rfl rfl rfl rfl
    (σ := σArg) (by decide) ok_env.2.1 hM hA hm hpc
    (fun _ _ ↦ fresh_arg he hs ((hg 17 (by decide)).trans h17) ((hg _ (by decide)).trans (hfx.regs .rdi))
      ((hg _ (by decide)).trans (hfx.regs .r9)) h174 (hA.kept.trans (hm.kept_ro hA.wf))) (fun q hq ↦ ?_)⟩
  obtain rfl : q = (.ptr 0 2904, 12, 0) := List.mem_singleton.mp hq
  show (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).base 0 + BitVec.ofInt 64 2904 =
    (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).base 12 + BitVec.ofInt 64 0
  rw [(env_bases (more := [(174, 1)]) rfl _ st'.data).1, hg 17 (by decide),
    Env.base_eq (show (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).regions[12]? =
      some (gOf σArg (c1193.envAt k g st.data) 174, 1) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← hb0]
  rfl

/-- **The second word's test** (1202 to 1216): the profile's leaf (1305) and the `free` at 1213 are dead; ghost 175 the
`segments` flag. -/
theorem env_niche (hp : Placed code k) (he : Entry c) {seg : Bool} (hs : SegArg c seg)
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) (hM : HeldM c bl M)
    (h171 : (g 171).toNat = 1) (h172 : (g 172).toNat = 2 ^ 64 - 1)
    (hA : AtD k c D c1202 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j < 173, g' j = g j) ∧ (g' 175).toNat = seg.toNat ∧
      AtD k c D c1216 (PMem c g0 bl M u h pt pg n used cells) g' st') st := by
  refine At2.walk hp hA wv1202 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (dead_tag (E := c1202.envAt k g st.data) h171 hc.1).elim, fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd
        ((dead_niche (E := c1202.envAt k g st.data) h172).symm.trans hc.1) (by decide), trivial⟩
  have hg : ∀ j < 173, gOf σFlag (c1202.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 173) (by simp [σFlag]) hj
  -- the flag's byte, as at the entry
  have hb12 : (c1202.envAt k g st.data).base 12 = rspOf c.m0 + 8#64 := by
    have h : (c1202.envAt k g st.data).base 0 + BitVec.ofInt 64 2904 =
        (c1202.envAt k g st.data).base 12 + BitVec.ofInt 64 0 :=
      hA.m.aliases (.ptr 0 2904) 12 0 (by decide)
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      (env_bases (more := [(174, 1)]) rfl g st.data).1,
      show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl] at h
    rw [← h]
    show rspOf c.m0 - BitVec.ofNat 64 frameSize + BitVec.ofInt 64 2904 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have hld : (Sym.load 12 0 1).eval (c1202.envAt k g st.data) = BitVec.ofNat 64 seg.toNat :=
    loadR hb12 (word_same (by
        rw [show rspOf c.m0 + 8#64 + BitVec.ofNat 64 0 = rspOf c.m0 + 8#64 from BitVec.add_zero _]
        exact hs.word) fun i hi ↦ by
      rw [show rspOf c.m0 + 8#64 + BitVec.ofNat 64 0 = rspOf c.m0 + 8#64 from BitVec.add_zero _]
      exact area_sameD he (more := [(52, 32), (156, 16), (174, 1)]) rfl rfl hA hs.area hi (hD _ _ hs.area i hi))
  refine .done _ ⟨_, hg, ?_, keep_edge he (A := c1202) (B := c1216) (mA := [(174, 1)]) (mB := []) rfl rfl rfl rfl rfl
    rfl (σ := σFlag) (by decide) ok_env.2.2 hM hA hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)⟩
  show (UnOp.apply (.zext .W8) .W32 ((Sym.load 12 0 1).eval (c1202.envAt k g st.data))).toNat = _
  rw [hld]
  cases seg <;> rfl

/-- **`DBG_PROF`'s lookup** (1153 to 1216): the profile is off; ghost 175 is the `segments` flag. -/
theorem env_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (henv : EnvLookupP c) {seg : Bool}
    (hs : SegArg c seg) (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) (hM : HeldM c bl M)
    (hA : AtD k c D c1153 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j < 171, g' j = g j) ∧ (g' 175).toNat = seg.toNat ∧
      AtD k c D c1216 (PMem c g0 bl M u h pt pg n used cells) g' st') st :=
  (env_call hp he hl henv hD hM hA).bind fun _ ⟨_, k1, t1, t2, h1⟩ ↦
    (env_tag hp he hs hM t1 h1).bind fun _ ⟨_, k2, h2⟩ ↦
      (env_niche hp he hs hD hM ((congrArg _ (k2 171 (by decide))).trans t1)
        ((congrArg _ (k2 172 (by decide))).trans t2) h2).mono fun _ ⟨g3, k3, f3, h3⟩ ↦
          ⟨g3, fun j hj ↦ (k3 j (by omega)).trans ((k2 j (by omega)).trans (k1 j hj)), f3, h3⟩

#guard_axioms env_run

end

end ProverX64V3Clmul.Execute.ExecOnce
