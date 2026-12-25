module

public import ProverX64V3Clmul.Execute.ExecOnce.Walks7
public import ProverX64V3Clmul.Execute.ExecOnce.EnvCall
public import ProverX64V3Clmul.Execute.ExecOnce.Fmt0

/-!
# `execute_once` (x86-64): `DBG_PROF`'s lookup, from its call (1192) to `.LExecuteExecuteOnce_202`

The one environment lookup of `execute_once`, `std::env::var::inner(&res, "DBG_PROF", 8)` (1192),
under the runtime's `EnvVarDbgProfSpec` (`Statement/Runtime/Env.lean`: `DBG_PROF` unset):

- `env_call`: `c1153` to `c1193`, the call's precondition (`envVarPre_of`) and its result, the tag
  `1` (ghost 171) and the second word `2 ^ 63` (ghost 172);
- `env_tag`: `c1193` to `c1202`; the profile's leaf (1291, the `je` at 1195) is dead (`dead_tag`);
- `env_niche`: `c1202` to `c1216`; the profile's leaf (1305, the `je` at 1209) is dead (`dead_tag`),
  so is the `NotUnicode` value's `free` (1213, the `jle` at 1212 not taken: `dead_niche`); RBP the
  `segments` flag (ghost 175);
- `env_step`: the three, `c1153` to `c1216`.

The facts carried (`PEnv`): the runtime with the function's blocks and the live blocks as at
`c1153`, the ghosts below 171, and every byte the lookup's code does not write (`EnvOff`: data
memory at `c1153`, neither the runtime's nor on the callees' stack nor in the frame's ranges
`envW`), so the caller carries its own facts of `c1153`'s memory by agreement.

**The profile's report (1346)** is reached only when `run.prof` is `Some` after `segments::run` or
`walk::<Mem>`. Both contracts state `run.prof = None` at every return: with the objects on `Ok`
(`WalkMem.ObjsAt`, the word at `240` of the `Run`), in the taken `Run` on an error (`RunTaken`).
`SegRunPost.prof_none` and `WalkMemPost.prof_none` read it off, `prof_ghost` gives the frame's word
at `1048` (ghost 185) and `dead_prof` the test: no contract changes.

The heap part of the cuts is `heap c ∨ D`, `D` the bytes the dispatch before `c1153` may have
changed (`ExecOnce.DispBack`'s `eoDispMem`, or none).

The hypotheses these steps name, each open:

- `EnvVarDbgProfSpec`: a conjunct of the runtime's `Contracts` (the user's `DBG_PROF` premise).
- `EoLabs c`: the areas of `RawTable::NEW`'s template and of `.LCPI475_0`. Producer: `ExecOnceStatics`
  (`EoLabs.of_statics`, `ExecOnceRo.pool` for the second).
- `SegArg c seg`: the `segments` byte above the return address. Producer: `ExecuteOncePre`'s
  `CallerObjs` and `WordAt (rspOf m + 8)`.
- The key's area and bytes: `Entry.key_of_statics`.
- `EnvLock c`: std's `ENV_LOCK` free at the entry (`EnvCall.lean` names its producer).
- `D` holds neither the key's bytes nor the lock's nor the flag's. Producer: the pool's memory and the scratches'
  lines apart from the statics and the caller's objects (`EnvApart`); trivial for no `D`.
- The runtime at `c1153` (`Fr.RtNow`) and DF clear: the steps before (`ExecOnce.Cuts4` to `Cuts6`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- At cut `B` with facts `P`, ghosts `g`, the heap part `heap c ∨ D`. -/
abbrev AtD [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize c.fr.Out (fun g a ↦ heap c g a ∨ D a) B P g st

/-- **The label regions past the dispatch** (`rs2`'s 10 and 11) are areas of the entry:
`RawTable::NEW`'s template and `.LCPI475_0`. -/
structure EoLabs [Kraken.Labels] (c : Call) : Prop where
  table : c.fr.Area (addrOf anon15) 32
  lcpi : c.fr.Area (addrOf lcpi0) 16

/-- **The stack argument `segments`**: the byte above the return address, an area of the entry apart
from the result and the `Vec`. -/
structure SegArg [Kraken.Labels] (c : Call) (seg : Bool) : Prop where
  word : WordAt c.m0.dmem (rspOf c.m0 + 8#64) 1 seg.toNat
  area : c.fr.Area (rspOf c.m0 + 8#64) 1
  res : Apart (rspOf c.m0 + 8#64) 1 c.res 296
  vec : Apart (rspOf c.m0 + 8#64) 1 c.vec 24

/-- **A byte the lookup's code leaves**, from the memory `d` with the runtime at `σ0`: data memory,
not the runtime's, off the callees' stack and the frame's ranges `envW`. -/
def EnvOff (c : Call) (σ0 : RtState) (d : DataMem) (a : BitVec 64) : Prop :=
  (d.get? a).isSome ∧ ¬σ0.own a ∧
    ¬InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) c.S a ∧
    ∀ q ∈ envW, ¬(c.fr.base.toNat + q.1 ≤ a.toNat ∧ a.toNat < c.fr.base.toNat + q.2)

/-- **After the lookup**, from the ghosts `g0` and the state `d0` at `c1153`, the runtime there at
`σ0` with the function's blocks `bl`: DF clear, the runtime with the same live blocks, the result
`Err(VarError::NotPresent)` (ghosts 171 and 172), the ghosts below 171 and the bytes of `EnvOff` as
at `c1153`. -/
structure PEnv [Kraken.Labels] (c : Call) (σ0 : RtState) (bl : List Region) (g0 : Nat → BitVec 64)
    (d0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ', c.fr.RtNow σ' bl d ∧ σ'.live = σ0.live
  tag : (g 171).toNat = 1
  niche : (g 172).toNat = 2 ^ 63
  ghosts : ∀ j < 171, g j = g0 j
  same : ∀ a, EnvOff c σ0 d0.dmem a → d.dmem.get? a = d0.dmem.get? a

/-- At `c1216`: and RBP (ghost 175) the `segments` flag. -/
structure PSeg [Kraken.Labels] (c : Call) (seg : Bool) (σ0 : RtState) (bl : List Region)
    (g0 : Nat → BitVec 64) (d0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PEnv c σ0 bl g0 d0 g d where
  flag : (g 175).toNat = seg.toNat

end

public section

/-! ## The dead leaves -/

/-- The profile's leaves (1291, 1305) are dead: the lookup's tag is `1`. -/
theorem dead_tag [Host] {E : Env} (h : (E.vars 171).toNat = 1) (hc : tagZero.eval E = true) :
    False := by
  rw [show tagZero.eval E = decide (E.vars 171 = 0#64) from zE, decide_eq_true_eq] at hc
  rw [hc] at h
  exact absurd h (by decide)

/-- The `jle` at 1212 is taken (1213 is dead): the lookup's second word `2 ^ 63` has its sign set. -/
theorem dead_niche [Kraken.Labels] {E : Env} (h : (E.vars 172).toNat = 2 ^ 63) :
    nicheLe.eval E = true := by
  have hm : (E.vars 172).msb = true := by
    rw [BitVec.msb_eq_decide, h]
    exact decide_eq_true (Nat.le_refl _)
  simp only [nicheLe, SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hm]
  rfl

/-- The test before the profile's report (1346) finds `None`. -/
theorem dead_prof [Kraken.Labels] {E : Env} (h : (E.vars 185).toNat = 2 ^ 64 - 1) :
    profNone.eval E = true := by
  simp only [profNone, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceSub]

/-- A word of 8 bytes, as `word` reads it. -/
theorem word_toNat {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    (word d a).toNat = v := by
  have h' : WordAt d a 8 (word d a).toNat := ProverX64V3Clmul.Hints.wordAt_of_kword fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range]
    exact get?_of_word h.1 hj'
  exact h'.2.symm.trans h.2

/-- **The objects' `Run` has its profile `None`**, the word at `240`. -/
theorem ObjsAt.prof_none {K d ma ra la x es bl}
    (h : WalkMem.ObjsAt K d ma ra la x es bl) : WordAt d (ra + 240#64) 8 (2 ^ 64 - 1) := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, hp, -⟩ := h.objs
  exact hp

/-- **`segments::run` leaves `run.prof` `None`**, whatever it returns. -/
theorem SegRunPost.prof_none [Kraken.Labels] {K E rt S σ plan prog threads x es bl m m'}
    (h : SegRunPost K E rt S σ plan prog threads x es bl m m') :
    WordAt m'.dmem (reg m .rcx + 240#64) 8 (2 ^ 64 - 1) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, r, -, hr⟩ := h
  match r, hr with
  | .ok (some _), ⟨_, ⟨_, _, ho⟩, _⟩ => exact ObjsAt.prof_none ho
  | .ok none, ⟨_, ⟨_, _, ho⟩, _⟩ => exact ObjsAt.prof_none ho
  | .error _, ⟨_, _, ht, _⟩ => exact ht.2.2.2.2

/-- **`walk::<Mem>` leaves `run.prof` `None`**, whatever it returns. -/
theorem WalkMemPost.prof_none [Kraken.Labels] {K rt S σ plan prog x es stop bl m m'}
    (h : WalkMem.WalkMemPost K rt S σ plan prog x es stop bl m m') :
    WordAt m'.dmem (reg m .rcx + 240#64) 8 (2 ^ 64 - 1) := by
  obtain ⟨⟨_, _, _, _, _, -, -, -, -, -, -, -, hr⟩, -⟩ := h
  split at hr
  · exact ObjsAt.prof_none hr.2.1
  · exact hr.2.1.2.2.2.2

/-- **Ghost 185 after the call**: `run.prof`'s first word, at `1048` of the frame (the `Run` is at
`808`). -/
theorem prof_ghost {d : DataMem} {b : BitVec 64} (h : WordAt d (b + 808#64 + 240#64) 8 (2 ^ 64 - 1)) :
    (word d (b + BitVec.ofNat 64 1048)).toNat = 2 ^ 64 - 1 := by
  refine word_toNat ?_
  rw [show b + BitVec.ofNat 64 1048 = b + 808#64 + 240#64 by rw [BitVec.add_assoc]; rfl]
  exact h

/-! ## Ghosts and cuts -/

/-- The ghosts below `σ`'s are kept. -/
theorem gOf_below [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1)
    {j : Nat} (hj : j < n) : gOf σ E j = E.vars j := by
  have h : σ.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have := hσ q hq
    simp only [bne_iff_ne, ne_eq]
    omega
  unfold gOf sv
  rw [h]
  rfl

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop}

/-- The frame's and `.LCPI475_0`'s bases at a cut past the dispatch. -/
theorem env_bases {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs2 ++ more)
    (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 11 = g 156 := by
  have h : ∀ (r : Nat) (p : Nat × Nat), r < rs2.length → rs2[r]? = some p →
      (B.envAt k g d).base r = g p.1 := fun r p hr hp ↦ by
    refine Env.base_eq (n := p.2) ?_
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left hr, hp]
    rfl
  exact ⟨h 0 (17, frameSize + 8) (by decide) rfl, h 11 (156, 16) (by decide) rfl⟩

/-- **The frame's alignment facts carry** between two cuts past the dispatch. -/
theorem frameAl_carry {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) {g g' : Nat → BitVec 64} {d d' : MachineData} (h17 : g' 17 = g 17)
    (h156 : g' 156 = g 156) (h : ∀ q ∈ frameAl, (q.1.eval (A.envAt k g d)).toNat < q.2) :
    ∀ q ∈ frameAl, (q.1.eval (B.envAt k g' d')).toNat < q.2 := fun q hq ↦ by
  obtain ⟨a0, a11⟩ := env_bases (k := k) hrsA g d
  obtain ⟨b0, b11⟩ := env_bases (k := k) hrsB g' d'
  have h0 := b0.trans (h17.trans a0.symm)
  have h11 := b11.trans (h156.trans a11.symm)
  have e : q.1.eval (B.envAt k g' d') = q.1.eval (A.envAt k g d) := by
    simp only [frameAl, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [alignFactAt, alignFact, Sym.eval, h0, h11]
  rw [e]
  exact h q hq

/-- **An area's bytes are as at the entry**, off `D`, at a cut whose dirty range is the frame. -/
theorem area_sameD (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtD k c D B P g st) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n)
    {i : Nat} (hi : i < n) (hD : ¬D (a + BitVec.ofNat 64 i)) :
    st.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  have hcl := he.ok.clean_of_area ha
  refine hA.frame _ fun h ↦ ?_
  rcases h with h | (h | h) | h | h
  · rw [hd] at h
    exact not_frame he hrs (hA.fixed.base_eq.trans rfl) ha hi h
  · exact Fr.heapish_not_clean h hcl hi rfl
  · exact hD h
  · exact hcl.2.2 i hi h
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- **A leaf that writes the ranges `envW` only** keeps the bytes off them. -/
theorem leaf_off {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtD k c D B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    (hW : writesWithin S envLim = true) {a : BitVec 64}
    (hoff : ∀ q ∈ envW, ¬(c.fr.base.toNat + q.1 ≤ a.toNat ∧ a.toNat < c.fr.base.toNat + q.2)) :
    st1.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hW a ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  have hb' : (B.envAt k g st.data).regions[0]? = some (b, sz) := hb
  rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq,
    show g 17 = c.fr.base from hA.fixed.base_eq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact hoff q' hq' ⟨h1, h2⟩

/-- **Every region of a cut past the dispatch, without a window, is clean.** -/
theorem rs2_clean (he : Entry c) (hl : EoLabs c) {B : Cut2} (hrs : B.rs = rs2)
    (hlb : B.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtD k c D B P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hlab : ∀ (l : Label) (j : Nat), labels2.lookup l = some j →
      (B.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hlb]; exact h)
  have hreg : (B.envAt k g st.data).regions = rs2.map fun p ↦ (g p.1, p.2) := by
    show B.regions g = _
    rw [Cut.regions, hrs]
  rw [hreg] at hr
  simp only [rs2, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr, hb with
  | 0, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, hr, _ => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, hr, _ => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, hr, _ => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, hr, _ => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "malloc") 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "calloc") 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "free") 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "memcpy") 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "bcmp") 9 (by decide)]; exact he.ok.got_clean (by decide)
  | 10, hr, hb => cases hr; rw [← hb, hlab anon15 10 (by decide)]; exact he.ok.clean_of_area hl.table
  | 11, hr, hb => cases hr; rw [← hb, hlab lcpi0 11 (by decide)]; exact he.ok.clean_of_area hl.lcpi
  | _ + 12, hr, _ => simp at hr

/-- `EoLabs`, from the statics at the contract's stack. -/
theorem EoLabs.of_statics {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem
      (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + frameSize)) objs) : EoLabs c := by
  have hr : (addrOf anon15, 32) ∈ segRunRoRegions := by
    unfold segRunRoRegions
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hs : (addrOf anon15, 32) ∈ segRunImageRegions := by
    simp only [segRunImageRegions, List.mem_append, hr, true_or, or_true]
  have hp : (addrOf lcpi0, 16) ∈ execOnceRoRegions :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnw := h.ro.noWrap _ hp
  refine ⟨⟨h.mapped _ hs, h.noWrap _ hs, Apart.symm' (h.offStack _ hs),
      fun i hi ↦ h.notOwned _ ⟨_, hs, inRange_of_lt (h.noWrap _ hs) hi⟩⟩,
    ⟨fun i hi ↦ ?_, hnw, Apart.symm' (h.ro.offStack _ hp),
      fun i hi ↦ h.ro.notOwned _ ⟨_, hp, inRange_of_lt hnw hi⟩⟩⟩
  rw [show addrOf lcpi0 = addrOf insertPoolLabel from rfl, h.ro.pool.1 i hi]
  rfl

/-! ## The call -/

/-- A byte of the lookup's result is a frame byte, `216` to `248` above the frame's base. -/
theorem envRes_frame (he : Entry c) {x : BitVec 64} (h : InRange (c.fr.base + 216#64) 32 x) :
    InRange c.fr.base (frameSize + 8) x ∧ c.fr.base.toNat + 216 ≤ x.toNat ∧
      x.toNat < c.fr.base.toNat + 248 := by
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have ho := frame_off he (o := 216) (by decide)
  have hF : frameSize = 2896 := rfl
  unfold NoWrap at hfn
  rw [inRange_iff (by rw [ho]; omega), ho] at h
  rw [inRange_iff hfn]
  omega

/-- **`std::env::var::inner("DBG_PROF")`'s call** (1192): `c1153` to `c1193`, the profile off: the
result's tag `1`, its second word `2 ^ 63`. -/
theorem env_call (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (henv : EnvVarDbgProfSpec c.rt c.S)
    (hkey : c.fr.Area (addrOf dbgProfKeyLabel) dbgProfKey.length ∧
      BytesAt c.m0.dmem (addrOf dbgProfKeyLabel) dbgProfKey)
    (hkD : ∀ i < 8, ¬D (addrOf dbgProfKeyLabel + BitVec.ofNat 64 i))
    (hlk : EnvLock c) (hlD : ∀ i < 12, ¬D (addrOf envLockLabel + BitVec.ofNat 64 i))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtD k c D c1153 P g st) (hdf : st.data.df = false) {σ0 : RtState} {bl : List Region}
    (hrt : c.fr.RtNow σ0 bl st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c1193 (PEnv c σ0 bl g st.data) g' st')
      st := by
  obtain ⟨hok, hwE, hcov⟩ := ok_c1153
  obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := call_c1153
  have hrs : c1153.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  refine At2.walk hp hA wv1153 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hW := callOk2_within hok
  have hkm : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hreg0 : (c1153.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
    rw [← h17]
    exact env_region0 hrs g st.data
  have hb0 : (c1153.envAt k g st.data).base 0 = c.fr.base := Env.base_eq hreg0
  -- the call's registers
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (c1153.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = c.fr.base + 216#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (c1153.envAt k g st.data).base 0 + BitVec.ofInt 64 216 = _
    rw [hb0, show BitVec.ofInt 64 216 = 216#64 from rfl]
  have hsi : reg st1.data .rsi = addrOf dbgProfKeyLabel := hm.regs .rsi _ hrsi
  have hdx : (reg st1.data .rdx).toNat = 8 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- the runtime
  have hrt1 : c.fr.RtNow σ0 bl st1.data := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  obtain ⟨hs1, -, hs4, hsb⟩ := stack_facts he
  have hF : frameSize = 2896 := rfl
  have halign : (rspOf st1.data).toNat % 16 = 8 := by
    have ha := he.align
    rw [hrsp1, hs4]
    omega
  -- the key, as at the entry
  have hk1 : BytesAt st1.data.dmem (addrOf dbgProfKeyLabel) dbgProfKey := fun i hi ↦ by
    refine Eq.trans ?_ (hkey.2 i hi)
    exact (hm.sameOutside_within hA.wf hW _ (not_frame he hrs h17 hkey.1 hi)).trans
      (area_sameD he hrs rfl hA hkey.1 hi (hkD i hi))
  have hks : ∀ i < 8, ¬scratchRet st1.data c.S (addrOf dbgProfKeyLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ ((readOk_area he hrsp1 hkm hkey.1 (Nat.le_refl _)).2.2 i hi).2.1
  -- the result's 32 bytes, in the frame
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 216) 32 :=
    he.ok.frame_clean.sub (show 216 + 32 ≤ frameSize + 8 by decide) (by decide)
  have hga : GotApart (c.fr.base + 216#64) 32 := fun l hl i hi hin ↦
    Apart.not_inRange (Apart.symm' (he.ok.frame_got hl)) (he.ok.2.2.2.2.1.1 l hl).2.1 hfn hi
      (envRes_frame he hin).1
  have hres : ∀ i < 32, ¬σ0.own (c.fr.base + 216#64 + BitVec.ofNat 64 i) ∧
      ¬scratchRet st1.data c.S (c.fr.base + 216#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine ⟨Fr.not_own_clean hrt1.own hc hi, fun hs ↦ ?_⟩
    have hx := frame_off he (o := 216 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hx
    unfold scratchRet at hs
    rw [hrsp1, inRange_iff (by rw [hsb]; omega), hsb, hx] at hs
    omega
  -- std's lock, as at the entry
  have hkL : ∀ i < 12, st1.data.dmem.get? (addrOf envLockLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf envLockLabel + BitVec.ofNat 64 i) := fun i hi ↦
    (hm.sameOutside_within hA.wf hW _ (not_frame he hrs h17 hlk.area hi)).trans
      (area_sameD he hrs rfl hA hlk.area hi (hlD i hi))
  have hEL : EnvLockAt c.S σ0
      (fun p ↦ InRange (reg st1.data .rdi) 32 p ∨ InRange (addrOf dbgProfKeyLabel) 8 p) st1.data := by
    refine ⟨hlk.word.of_agree fun i hi ↦ hkL i (Nat.lt_of_lt_of_le hi (by decide)),
      fun i hi ↦ hkm _ (hlk.area.1 i hi), hlk.area.2.1, hlk.got, fun i hi ↦
        ⟨((readOk_area he hrsp1 hkm hlk.area (Nat.le_refl _)).2.2 i hi).2.1,
          Fr.not_own_clean hrt1.own (he.ok.clean_of_area hlk.area) hi, ?_⟩⟩
    rw [hdi]
    rintro (h | h)
    · exact Apart.not_inRange (Apart.symm' (he.ok.area_frame hlk.area)) hlk.area.2.1 hfn hi
        (envRes_frame he h).1
    · exact hlk.key i hi h
  have hPc : EnvVarPre c.rt c.S σ0 st1.data :=
    envVarPre_of hpre halign hdf1 hdx hsi hk1 hkey.1.2.1 hks
      (by rw [hdi]; exact mapped_kept hkm hc.2.1) (by rw [hdi]; exact hc.1) (by rw [hdi]; exact hga)
      (by rw [hdi]; exact hres) hEL
  -- the call, then `c1193`
  refine (At2.call (B := c1193) (P' := PEnv c σ0 bl g st.data)
    (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc (henv σ0) hPc rfl (σ := []) (res := [])
    (resM := envRes) (p := 12) (lim := lim0) (clim := [(0, 216, 248)]) (cp := [])
    (Rc := c.fr.rtFoot σ0 st1.data fun _ ↦ False) hok fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hng, hlive, hh, hw0, hw1⟩, hdf2⟩ := hq
  rw [hdi] at hpost hw0 hw1
  have hgk : ∀ j < 171, gC [] [] envRes (c1153.envAt k g st.data) st2.data j = g j := fun j hj ↦
    gC_gok [] [] envRes (c1153.envAt k g st.data) st2.data j (by
      simp only [exOf, envRes, List.map_nil, List.nil_append, List.map_cons, List.contains_eq_mem,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not]
      omega)
  have hce := Fr.callEff_gift he.ok hrt1 hrsp1 hkm hpost (E := c1153.envAt k g st.data)
    (B := c1193) (g' := gC [] [] envRes (c1153.envAt k g st.data) st2.data) (p := 12)
    (clim := [(0, 216, 248)])
    (fun a ha ↦ ⟨(0, 216, 248), List.mem_singleton_self _, c.fr.base, frameSize + 8, hreg0,
      (envRes_frame he ha).2.1, (envRes_frame he ha).2.2⟩)
    (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi ↦ ⟨Fr.not_own_clean hrt1.own (rs2_clean he hl rfl rfl hA hr) hi,
      fun h ↦ (rs2_clean he hl rfl rfl hA hr).2.2 i hi (he.ok.scratch_out hrsp1 h)⟩)
  refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := c1193) (p := 12) (by decide),
    fun q hq ↦ (by cases hq), ?_, fun a ha ↦ ?_, ?_⟩
  · exact frameAl_carry (A := c1153) (B := c1193) (mA := []) (mB := []) rfl rfl
      (hgk 17 (by decide)) (hgk 156 (by decide)) fun q hq ↦ hA.m.bounds q.1 q.2 hq
  · exact ha.elim (fun h ↦ .inl (covered_all (gC_gok [] [] envRes _ st2.data) hcov h))
      fun h ↦ .inr (.inl h)
  · refine ⟨hdf2, ⟨σ', hrt1.same_of hkm hpost hng (.of_eq hlive) hh, hlive⟩, ?_, ?_, hgk,
      fun a ⟨hmap, hown, hst, hoff⟩ ↦ ?_⟩
    · show (word st2.data.dmem ((c1153.envAt k g st.data).base 0 + BitVec.ofNat 64 216)).toNat = 1
      rw [hb0]
      exact word_toNat hw0
    · show (word st2.data.dmem ((c1153.envAt k g st.data).base 0 + BitVec.ofNat 64 224)).toNat =
        2 ^ 63
      rw [hb0, show c.fr.base + BitVec.ofNat 64 224 = c.fr.base + 216#64 + 8#64 by
        rw [BitVec.add_assoc]; rfl]
      exact word_toNat hw1
    · have e1 := leaf_off hrs hA hm hwE hoff
      refine (hpost.2.2.2.1 a ?_).trans e1
      rintro (h | h | h | h)
      · exact hown h
      · have hbs : c.fr.base - BitVec.ofNat 64 c.S =
            rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := he.ok.base_sub
        unfold scratch at h
        rw [hrsp1, hbs] at h
        exact hst h
      · exact hoff (216, 248) (by decide) (envRes_frame he h).2
      · rw [← e1, Option.isNone_iff_eq_none.mp h] at hmap
        exact absurd hmap (by decide)

/-! ## The tests -/

/-- **`PEnv` after a leaf** that writes the frame's ranges `envW` only, the ghosts below 173 kept. -/
theorem PEnv.leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtD k c D B P g st) {σ0 : RtState} {bl : List Region} {g0 : Nat → BitVec 64}
    {d0 : MachineData} (h : PEnv c σ0 bl g0 d0 g st.data) {S : SState}
    (hm : Match (B.envAt k g st.data) S st1.data) (hW : writesWithin S lim0 = true)
    (hwE : writesWithin S envLim = true) (hg : ∀ j < 173, g' j = g j) :
    PEnv c σ0 bl g0 d0 g' st1.data := by
  obtain ⟨σ', hrt, hlive⟩ := h.rt
  exact
    { df := hm.df.trans h.df
      rt := ⟨σ', rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt), hlive⟩
      tag := by rw [hg 171 (by decide)]; exact h.tag
      niche := by rw [hg 172 (by decide)]; exact h.niche
      ghosts := fun j hj ↦ (hg j (by omega)).trans (h.ghosts j hj)
      same := fun a ha ↦ (leaf_off hrs hA hm hwE ha.2.2.2).trans (h.same a ha) }

/-- **The flag's window** (`c1202`'s region 12) is new: the stack argument's byte, read-only. -/
theorem fresh_arg (he : Entry c) {seg : Bool} (hs : SegArg c seg) {g' : Nat → BitVec 64}
    (h17 : g' 17 = c.fr.base) (hrdi : g' Reg64.rdi.idx = c.res) (hr9 : g' Reg64.r9.idx = c.vec)
    (h174 : g' 174 = rspOf c.m0 + 8#64) {d : MachineData} (hk : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d c.fr.Out c1202 g' 12 := by
  have hcl := he.ok.clean_of_area hs.area
  have hlen : ∀ r b n, (c1202.regions g')[r]? = some (b, n) → r < 13 := fun r b n h ↦ by
    rw [Cut.regions_get] at h
    by_contra hc
    rw [List.getElem?_eq_none (show c1202.rs.length ≤ r by simp only [show c1202.rs.length = 13 from rfl]; omega)] at h
    cases h
  intro r hr b n hb
  obtain rfl : r = 12 := by have := hlen r b n hb; omega
  have hb' : some (g' 174, 1) = some (b, n) := hb
  rw [Option.some.injEq, Prod.mk.injEq, h174] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨mapped_kept hk hcl.2.1, hcl.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ ↦ hcl.2.2,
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

/-- The frame's writes are covered at an edge between two cuts whose dirty range is the frame, the
heap part `heap c ∨ D`. -/
theorem frame_covD {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    {g g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {d d' : MachineData} (a : BitVec 64)
    (h : InLim (A.envAt k g d) (A.dirty ++ lim0) a ∨ heap c g a ∨ D a) :
    InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a ∨ D a := by
  rcases h with h | h | h
  · exact (frame_cov (c := c) hrsA hrsB hdA hdB h17 a (.inl h)).imp_right .inl
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **The tag's test** (1193 to 1202): the profile's leaf (1291) is dead, to `c1202`. -/
theorem env_tag (hp : Placed code k) (he : Entry c) {seg : Bool} (hs : SegArg c seg) {σ0 : RtState}
    {bl : List Region} {g0 : Nat → BitVec 64} {d0 : MachineData} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtD k c D c1193 (PEnv c σ0 bl g0 d0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c1202 (PEnv c σ0 bl g0 d0) g' st') st := by
  have hP : PEnv c σ0 bl g0 d0 g st.data := hA.p
  obtain ⟨hok, hwE⟩ := ok_c1193
  have hfx := hA.fixed
  refine At2.walk hp hA wv1193 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (dead_tag (E := c1193.envAt k g st.data) hP.tag hc.1).elim,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + c1202.i) := hpc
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
  refine .done _ ⟨_, At2.next hA hm hpc' hok
    (fresh_arg he hs ((hg 17 (by decide)).trans h17) ((hg _ (by decide)).trans (hfx.regs .rdi))
      ((hg _ (by decide)).trans (hfx.regs .r9)) h174 (hA.kept.trans (hm.kept_ro hA.wf)))
    (fun q hq ↦ ?_)
    (frameAl_carry (A := c1193) (B := c1202) (mA := []) (mB := [(174, 1)]) rfl rfl
      (hg 17 (by decide)) (hg 156 (by decide)) fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (frame_covD (A := c1193) (B := c1202) (mA := [(52, 32), (156, 16)])
      (mB := [(52, 32), (156, 16), (174, 1)]) rfl rfl rfl rfl (hg 17 (by decide)))
    (PEnv.leaf he (more := [(52, 32), (156, 16)]) rfl hA hP hm (edgeOk2_within hok) hwE hg)⟩
  obtain rfl : q = (.ptr 0 2904, 12, 0) := List.mem_singleton.mp hq
  show (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).base 0 + BitVec.ofInt 64 2904 =
    (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).base 12 + BitVec.ofInt 64 0
  rw [(env_bases (more := [(174, 1)]) rfl _ st'.data).1, hg 17 (by decide),
    Env.base_eq (show (c1202.envAt k (gOf σArg (c1193.envAt k g st.data)) st'.data).regions[12]? =
      some (gOf σArg (c1193.envAt k g st.data) 174, 1) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← hb0]
  rfl

/-- **The second word's test** (1202 to 1216): the profile's leaf (1305) and the `NotUnicode`
value's `free` (1213) are dead, to `c1216` with the `segments` flag. -/
theorem env_niche (hp : Placed code k) (he : Entry c) {seg : Bool} (hs : SegArg c seg)
    (hfD : ¬D (rspOf c.m0 + 8#64)) {σ0 : RtState} {bl : List Region} {g0 : Nat → BitVec 64}
    {d0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtD k c D c1202 (PEnv c σ0 bl g0 d0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c1216 (PSeg c seg σ0 bl g0 d0) g' st')
      st := by
  have hP : PEnv c σ0 bl g0 d0 g st.data := hA.p
  obtain ⟨hok, hwE⟩ := ok_c1202
  refine At2.walk hp hA wv1202 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (dead_tag (E := c1202.envAt k g st.data) hP.tag hc.1).elim,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ absurd
        ((dead_niche (E := c1202.envAt k g st.data) hP.niche).symm.trans hc.1) (by decide), trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + c1216.i) := hpc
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
  have hld : (c1202.envAt k g st.data).load 12 0 1 = BitVec.ofNat 64 seg.toNat := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb12,
      show rspOf c.m0 + 8#64 + BitVec.ofNat 64 0 = rspOf c.m0 + 8#64 from BitVec.add_zero _,
      ← hs.word.2]
    refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
    obtain rfl : i = 0 := by omega
    refine area_sameD he (more := [(52, 32), (156, 16), (174, 1)]) rfl rfl hA hs.area hi ?_
    rw [show rspOf c.m0 + 8#64 + BitVec.ofNat 64 0 = rspOf c.m0 + 8#64 from BitVec.add_zero _]
    exact hfD
  refine .done _ ⟨_, At2.next hA hm hpc' hok (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (frameAl_carry (A := c1202) (B := c1216) (mA := [(174, 1)]) (mB := []) rfl rfl
      (hg 17 (by decide)) (hg 156 (by decide)) fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (frame_covD (A := c1202) (B := c1216) (mA := [(52, 32), (156, 16), (174, 1)])
      (mB := [(52, 32), (156, 16)]) rfl rfl rfl rfl (hg 17 (by decide)))
    { toPEnv := PEnv.leaf he (more := [(52, 32), (156, 16), (174, 1)]) rfl hA hP hm
        (edgeOk2_within hok) hwE hg
      flag := ?_ }⟩
  show (UnOp.apply (.zext .W8) .W32 ((c1202.envAt k g st.data).load 12 0 1)).toNat = _
  rw [hld]
  cases seg <;> rfl

/-- **`DBG_PROF`'s lookup, discharged**: from `c1153`, under `EnvVarDbgProfSpec`, the run reaches
`.LExecuteExecuteOnce_202` (`c1216`) with the profile off and nothing freed, RBP the `segments`
flag, the runtime's live blocks and the bytes off the lookup's (`EnvOff`) as at `c1153`. -/
theorem env_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (henv : EnvVarDbgProfSpec c.rt c.S)
    (hkey : c.fr.Area (addrOf dbgProfKeyLabel) dbgProfKey.length ∧
      BytesAt c.m0.dmem (addrOf dbgProfKeyLabel) dbgProfKey)
    (hkD : ∀ i < 8, ¬D (addrOf dbgProfKeyLabel + BitVec.ofNat 64 i))
    (hlk : EnvLock c) (hlD : ∀ i < 12, ¬D (addrOf envLockLabel + BitVec.ofNat 64 i)) {seg : Bool}
    (hs : SegArg c seg) (hfD : ¬D (rspOf c.m0 + 8#64))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtD k c D c1153 P g st) (hdf : st.data.df = false) {σ0 : RtState} {bl : List Region}
    (hrt : c.fr.RtNow σ0 bl st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', AtD k c D c1216 (PSeg c seg σ0 bl g st.data) g' st') st :=
  Eventually.bind (env_call hp he hl henv hkey hkD hlk hlD hA hdf hrt) fun _ ⟨_, h1⟩ ↦
    Eventually.bind (env_tag hp he hs h1) fun _ ⟨_, h2⟩ ↦ env_niche hp he hs hfD h2

end

end ProverX64V3Clmul.Execute.ExecOnce
