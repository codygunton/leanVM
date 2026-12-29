module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Tab
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.WalkArm

/-!
# The arms, the initializer's call and `TABLES` built

From `arm j` (instruction `pc`, its tag `j`) the arm reads its offsets and the words of its
instruction (`arm_ot`: `Opnds`, `Tup` of `known0 j`), then tests `TABLES`' `Once` word: not `0`,
to the initializer's call (`ini j`, `Pini`); `0`, to `TABLES` built (`tab j b`, `to_tab`). A
`KECCAK` whose flags no word encodes (`.LBB188_87`) is dead: its flags are valid
(`flags_refute`). The initializer's call (`ini_step`, `GInitCall`) returns to `rin j`, `TABLES`
built, which goes on to `tab j b` (`rin_step`).

At `tab j b`, region `12` is `TABLES`' first buffer: born exactly when it was not one of
`TABLES`' buffers at the entry (`b`; then it was not live at the entry, `TabFrom`, and was handed
out since, `NewFrom`), the function's to read otherwise (`fresh_tab`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Shim (encode gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the initializer's call** of arm `j`: the inner facts, `TABLES` not built (its `Once`
word not `0`). -/
def Pini (pc j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  F rt r pc j (known0 j) false g d ∧ wordOf d.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0

end

/-- A ghost a substitution's first part names. -/
theorem sv_append_left {σ τ : List (Nat × Sym)} {q : Nat} {v : Sym} (h : σ.lookup q = some v) :
    sv (σ ++ τ) q = v := by
  unfold sv
  rw [lookup_append_some h]
  rfl

/-- A `DEREF`'s flag `mode = k`, from its mode byte. -/
theorem derefSym_cev (mode : LeanVM.Semantics.DerefMode) :
    cev (fun o ↦ if o = 1 then some (derefIdx mode) else none) (derefSym 1) =
        some (BitVec.ofNat 64 (if mode = .pc then 1 else 0)) ∧
      cev (fun o ↦ if o = 1 then some (derefIdx mode) else none) (derefSym 2) =
        some (BitVec.ofNat 64 (if mode = .fp then 1 else 0)) := by
  cases mode <;> exact ⟨rfl, rfl⟩

theorem vOf_lt {f : LeanVM.Semantics.KeccakFlagBits} {o v : Nat} (h : vOf f o = some v) :
    o < 8 := by
  match o, h with
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  | 0, h => simp [vOf] at h
  | _ + 8, h => simp [vOf] at h

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **The arm's offsets and the words it reads**, under the ghosts `σArm j Sy` (then `τ`) over the
arm's environment: the offsets the `u32`s of the instruction, `SET`'s limbs, `DEREF`'s flags, a
`KECCAK`'s flag word (its value under the leaf's conditions, `flags_value`). -/
theorem arm_ot (hr : r.Ok rt S) (hS : fsz ≤ S) {pc j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} {Pa : (Nat → BitVec 64) → MachineData → Prop}
    (hA : r.At S (arm j) Pa g st) (hcore : Core rt r pc j g st.data) {Sy : SState}
    {cs : List (SBool × Bool)} (hc : CondsOk ((arm j).envAt r.k g st.data) cs)
    (hfl : j = 5 → flagsWord cs ((Sy.reg .r15).getD (.lit 0)) = true) (τ : List (Nat × Sym)) :
    Opnds r pc (gOf (σArm j Sy ++ τ) ((arm j).envAt r.k g st.data)) ∧
      Tup r pc (known0 j) (gOf (σArm j Sy ++ τ) ((arm j).envAt r.k g st.data)) := by
  let E := (arm j).envAt r.k g st.data
  obtain ⟨hpc, htag, -, -, h35, ⟨-, -, -, -, h33, -⟩, -, -⟩ := hcore
  have hL : ∀ o n, o + n ≤ 48 → E.load 11 o n =
      BitVec.ofNat 64 (wordOf (instrMem r) (instrAddr r pc + BitVec.ofNat 64 o) n) :=
    fun o n hon => instr_load hr hS hA rfl rfl rfl hpc h33 h35 hon
  have hop := instr_opAt hr hpc
  have hget : r.prog[pc]? = some r.prog[pc] := List.getElem?_eq_getElem hpc
  -- an offset: a `u32` of the instruction
  have key : ∀ s o x, (σArm j Sy).lookup (100 + s) = some (ld4 o) → o + 4 ≤ 48 →
      u32At (instrMem r) (instrAddr r pc) o = x →
      x < 2 ^ 32 ∧ gOf (σArm j Sy ++ τ) E (100 + s) = BitVec.ofNat 64 x := fun s o x hl ho hx => by
    refine ⟨hx ▸ wordOf4_lt _ _, ?_⟩
    show (sv _ _).eval E = _
    rw [sv_append_left hl]
    show E.load 11 o 4 = _
    rw [hL o 4 ho, ← hx]
    rfl
  -- a word the arm reads into ghost `80 + i`
  have word : ∀ i v x, (σArm j Sy).lookup (80 + i) = some v → v.eval E = BitVec.ofNat 64 x →
      gOf (σArm j Sy ++ τ) E (80 + i) = BitVec.ofNat 64 x := fun i v x hl hv => by
    show (sv _ _).eval E = _
    rw [sv_append_left hl, hv]
  refine ⟨fun op h s hs => ?_, fun op h i hi => ?_⟩ <;>
    obtain rfl := Option.some.inj (hget.symm.trans h)
  · generalize hp : r.prog[pc] = op at hop htag hs ⊢
    cases op with
    | xor a b c =>
      subst htag
      obtain ⟨-, h4, h8, h12⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      · exact key 0 4 a rfl (by omega) h4
      · exact key 1 8 b rfl (by omega) h8
      · exact key 2 12 c rfl (by omega) h12
    | mul a b c =>
      subst htag
      obtain ⟨-, h4, h8, h12⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      · exact key 0 4 a rfl (by omega) h4
      · exact key 1 8 b rfl (by omega) h8
      · exact key 2 12 c rfl (by omega) h12
    | set o k =>
      subst htag
      obtain ⟨-, h4, -⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      exact key 0 4 o rfl (by omega) h4
    | deref o1 o2 o3 mode =>
      subst htag
      obtain ⟨-, -, h4, h8, h12⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      · exact key 0 4 o1 rfl (by omega) h4
      · exact key 1 8 o2 rfl (by omega) h8
      · exact key 2 12 o3 rfl (by omega) h12
    | jump a b c =>
      subst htag
      obtain ⟨-, h4, h8, h12⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      · exact key 0 4 a rfl (by omega) h4
      · exact key 1 8 b rfl (by omega) h8
      · exact key 2 12 c rfl (by omega) h12
    | keccak m tail b8 cap out x f =>
      subst htag
      obtain ⟨-, -, -, -, -, -, -, -, h8, h12, h16, h20, h24, h28, h32, h36, h40, h44⟩ := hop
      simp only [opnds, List.length_cons, List.length_nil] at hs
      interval_cases s
      · exact key 0 8 _ rfl (by omega) h8
      · exact key 1 12 _ rfl (by omega) h12
      · exact key 2 16 _ rfl (by omega) h16
      · exact key 3 20 _ rfl (by omega) h20
      · exact key 4 24 _ rfl (by omega) h24
      · exact key 5 28 _ rfl (by omega) h28
      · exact key 6 32 _ rfl (by omega) h32
      · exact key 7 36 _ rfl (by omega) h36
      · exact key 8 40 _ rfl (by omega) h40
      · exact key 9 44 _ rfl (by omega) h44
  · generalize hp : r.prog[pc] = op at hop htag hi ⊢
    cases op with
    | xor _ _ _ | mul _ _ _ | jump _ _ _ => subst htag; cases hi
    | set o k =>
      subst htag
      obtain ⟨-, -, h8, h16, h24⟩ := hop
      obtain rfl | rfl | rfl : i = 2 ∨ i = 3 ∨ i = 4 := by simpa [known0, opTag] using hi
      rw [tupOf_getD]
      · exact word 2 _ _ rfl (by
          show E.load 11 8 8 = _
          rw [hL 8 8 (by omega)]
          exact congrArg _ h8)
      · exact word 3 _ _ rfl (by
          show E.load 11 16 8 = _
          rw [hL 16 8 (by omega)]
          exact congrArg _ h16)
      · exact word 4 _ _ rfl (by
          show E.load 11 24 8 = _
          rw [hL 24 8 (by omega)]
          exact congrArg _ h24)
    | deref o1 o2 o3 mode =>
      subst htag
      obtain ⟨-, h1, -⟩ := hop
      have hv : ∀ o x, (fun o ↦ if o = 1 then some (derefIdx mode) else none) o = some x →
          E.load 11 o 1 = BitVec.ofNat 64 x := fun o x h => by
        simp only at h
        split at h
        · subst_vars
          cases h
          rw [hL 1 1 (by omega), wordOf_one]
          exact congrArg _ h1
        · cases h
      obtain rfl | rfl : i = 4 ∨ i = 5 := by simpa [known0, opTag] using hi
      rw [tupOf_getD]
      · exact word 4 _ _ rfl (cev_eval hv _ (derefSym_cev mode).1)
      · exact word 5 _ _ rfl (cev_eval hv _ (derefSym_cev mode).2)
    | keccak m tail b8 cap out x f =>
      subst htag
      obtain rfl : i = 11 := by simpa [known0, opTag] using hi
      have hv : ∀ o v, vOf f.toKeccakFlagBits o = some v → E.load 11 o 1 = BitVec.ofNat 64 v :=
        fun o v h => by
          rw [hL o 1 (by have := vOf_lt h; omega), wordOf_one]
          exact congrArg _ (vOf_byte hop h)
      rw [tupOf_keccak]
      exact word 11 _ _ rfl (flags_value (hfl rfl) hv hc)

omit [Host] in
/-- The arm's ghosts keep `TABLES`' and the frame's base ghosts. -/
theorem σArm_low (j : Nat) (Sy : SState) : ∀ p ∈ σArm j Sy, 80 ≤ p.1 := by
  intro p hp
  unfold σArm at hp
  split at hp <;>
    first
    | (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
       rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp)
    | (simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
       rcases hp with rfl | ⟨s, hs, rfl⟩
       · simp
       · show 80 ≤ 100 + s; omega)

/-- **`TABLES`' first buffer is a new region of `tab j b`**, born exactly when it was not one of
`TABLES`' buffers at the entry. -/
theorem fresh_tab (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} {g' : Nat → BitVec 64} {d : MachineData}
    (h17 : g' 17 = rspOf r.m0 - BitVec.ofNat 64 fsz) (h5 : g' 5 = reg r.m0 .rdi)
    (h23 : g' 23 = addrOf gPowTablesLabel) {σ : RtState}
    (hrt : ProverAsm.Bus.X64.RtAt rt r.σ0 r.m0 σ d) (hnf : NewFrom r.σ0 r.m0 σ)
    (htf : TabFrom Tb r.σ0 r.m0 d.dmem) {cap : Nat} (hblk : (g' 74, 8 * cap) ∈ gPowBlocks d.dmem)
    (hlive : (g' 74, 8 * cap) ∈ σ.live) (hcap : 2 ^ 16 ≤ cap) {b : Bool}
    (hbdef : b = true ↔ (g' 74, 8 * cap) ∈ gPowBlocks r.m0.dmem) :
    Fresh2 r.m0 d (Out r.σ0 S r.m0) (tab j b) g' 12 := by
  have hpre := hr.2
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hmapB, hnwB, -⟩ := hrt.2.1.1.2.2 _ hlive
  dsimp only at hmapB hnwB
  unfold NoWrap at hnwB
  -- the entry's buffers: live then; the others: not live then, handed out since
  have hcase : (g' 74, 8 * cap) ∈ gPowBlocks r.m0.dmem ∨ (g' 74, 8 * cap) ∉ r.σ0.live :=
    htf.2.1 _ hblk
  have hentry : (g' 74, 8 * cap) ∈ gPowBlocks r.m0.dmem → (g' 74, 8 * cap) ∈ r.σ0.live :=
    fun h => gPowBlocks_live (pre_tables hpre).1 h
  intro q hq bb n hb
  have hlt := regions_lt (B := (tab j b).toCut) hb
  have hlen : (tab j b).rs.length = 13 := rfl
  obtain rfl : q = 12 := by omega
  rw [Cut.regions_get] at hb
  simp only [show (tab j b).rs[12]? = some (74, 48) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hbyte : ∀ i < 48, ¬scratchRet r.m0 S (g' 74 + BitVec.ofNat 64 i) := fun i hi =>
    live_off_stack hpre hnf hlive (by dsimp only; omega)
  refine ⟨fun i hi => hmapB i (by omega), by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro => ?_, fun hnb i hi => ?_, fun hb' i hi => ?_⟩
  · have hro2 : r2 ∉ (tab j b).ro := hro.resolve_left (by simp [tab, ecut, mk, roBase])
    have hlt2 := regions_lt (B := (tab j b).toCut) hb2
    have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 8 := by
      rw [hlen] at hlt2
      revert hro2 hne
      interval_cases r2 <;> simp [tab, ecut, mk, roBase]
    rw [Cut.regions_get] at hb2
    rcases hr2 with rfl | rfl | rfl
    all_goals simp only [tab, ecut, mk, baseRs, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    all_goals obtain ⟨rfl, rfl⟩ := hb2
    · -- the frame: on the stack
      refine apart_of_bytes (by unfold NoWrap; rw [h17, toNat_sub_ofNat (by omega)]; omega)
        (by omega) (by omega) fun i hi hin => hbyte i hi ?_
      rw [h17, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega),
        toNat_sub_ofNat (by omega)] at hin
      exact frame_stack hpre hS (by omega) (by omega)
    · -- the slot
      rw [show g' Reg64.rdi.idx = g' 5 from rfl, h5]
      rcases hcase with h | h
      · have hap := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h
        unfold Apart at hap ⊢
        dsimp only at hap
        omega
      · refine apart_of_bytes (by
          have := (hpre.2.2.2.2.2.2.2.2.2.2.2.1.1 (reg r.m0 .rdi, 216) (by simp)); exact this)
          (by omega) (by omega) fun i hi hin => ?_
        have hin' := (inRange_iff (by
          have := (hpre.2.2.2.2.2.2.2.2.2.2.2.1.1 (reg r.m0 .rdi, 216) (by simp)); exact this)).mp hin
        obtain ⟨o, ho, he⟩ := addr_of_range hin'.1 hin'.2
        have hm := res_mine hpre ho
        rw [← he] at hm
        exact (hnf _ hlive h i (by dsimp only; omega)).elim hm.2.1 hm.not_unm
    · -- `TABLES`
      rw [h23]
      have := live_tables_apart hpre hrt hnf hlive
      simp only [tablesRegion] at this
      unfold Apart at this ⊢
      omega
  · -- not born: a buffer at the entry, live then
    have h0 : (g' 74, 8 * cap) ∈ gPowBlocks r.m0.dmem := by
      refine hbdef.mp ?_
      cases b
      · exact absurd (List.mem_singleton_self 12) hnb
      · rfl
    refine fun ho => (out_cases hpre ho).elim (fun h => ?_) (fun h => hbyte i hi h)
    exact (pre_rt hpre).2.2.1.1 _ (hentry h0) i (by dsimp only; omega) h
  · -- born: not one of the entry's buffers, so not live then, handed out since
    have h0 : (g' 74, 8 * cap) ∉ gPowBlocks r.m0.dmem := by
      intro h
      have hb1 := hbdef.mpr h
      subst hb1
      exact absurd hb' (by simp [tab, ecut, mk])
    rcases hnf _ hlive (hcase.resolve_left h0) i (by dsimp only; omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **A leaf at `tab j b`** from a cut `A` of the arm (`Core`, `TABLES` built), the ghosts
`σ` giving ghost `74` as the load of `TABLES + 8`: at `tab j b` for the `b` of its buffer. -/
theorem to_tab (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {pc j : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : r.At S A Pa g st) (hAok : CutOk A)
    (hcore : Core rt r pc j g st.data) (hbt : Built st.data) {Sy : SState}
    (hm : Match (A.envAt r.k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + tabAt.getD j 0)) {σ : List (Nat × Sym)}
    (hok0 : nextOk σ A (tab j false) 12 Sy = true) (hok1 : nextOk σ A (tab j true) 12 Sy = true)
    (h74 : sv σ 74 = .load 8 8 8) (hlow : ∀ p ∈ σ, 56 ≤ p.1)
    (hot : Opnds r pc (gOf σ (A.envAt r.k g st.data)) ∧
      Tup r pc (known0 j) (gOf σ (A.envAt r.k g st.data))) :
    ∃ b g', r.At S (tab j b) (Ptab rt r pc j) g' st' := by
  have hpre := hr.2
  obtain ⟨hrs, hlab, hdo⟩ := hAok
  have hc0 : A.rs[0]? = some (17, fsz + 8) := hrs 0 (by omega)
  let E := A.envAt r.k g st.data
  let g' := gOf σ E
  have hw : writesWithin Sy limF = true := edge_writes (by
    simp only [nextOk, Bool.and_eq_true] at hok0
    exact hok0.1.1)
  have hts := tables_leaf hpre hS hA hc0 hm hw rfl
  have hk : ∀ q < 56, g' q = g q := fun q hq => by
    show (sv σ q).eval E = _
    rw [sv_of_none fun p hp he => by have := hlow p hp; omega]
    rfl
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (hrs 8 (by omega)) (by rw [hlab]; rfl)
  have hb8 : E.base 8 = addrOf gPowTablesLabel := by
    rw [Env.base_eq (n := 56) (show (A.regions g)[8]? = some (g 23, 56) by
      rw [Cut.regions_get, hrs 8 (by omega)]; rfl), h23]
  -- ghost `74`: `TABLES`' first buffer
  have hg74 : g' 74 = BitVec.ofNat 64 (wordOf st'.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 8) 8) := by
    show (sv σ 74).eval E = _
    rw [h74]
    show E.load 8 8 8 = _
    rw [env_load, hb8]
    congr 1
    exact (wordOf_eq fun i hi => by rw [Repr.addr_add]; exact hts _ (by omega)).symm
  have hcore' := core_leaf hpre hS hA hc0 hm hw rfl hcore (g' := g') fun i h1 h2 => hk i (by omega)
  have hbt' := built_leaf hpre hS hA hc0 hm hw rfl hbt
  have hPt : Ptab rt r pc j g' st'.data := ⟨⟨hcore', hot.1, hot.2, fun _ => hbt'⟩, hg74⟩
  obtain ⟨cap, hblk, hcap, -, -⟩ := tab_word hPt
  obtain ⟨-, σr, hrtσ, htab, -, -, -, hnf, -, htf, -⟩ := hcore'.2.2.2.2.2.2.1
  have hlive := gPowBlocks_live htab hblk
  obtain ⟨b, hbdef⟩ : ∃ b : Bool, (b = true ↔ (g' 74, 8 * cap) ∈ gPowBlocks r.m0.dmem) :=
    ⟨decide _, decide_eq_true_iff⟩
  have hok : nextOk σ A (tab j b) 12 Sy = true := by
    cases b
    · exact hok0
    · exact hok1
  refine ⟨b, g', F_next (B := tab j b) hr hS hA hcore hc0 hm hpc hok
    (fresh_tab hr hS (by rw [hk 17 (by omega)]; exact base17 hA)
      (by rw [hk 5 (by omega)]; exact hA.fixed.regs .rdi) (by rw [hk 23 (by omega)]; exact h23)
      hrtσ hnf htf hblk hlive hcap hbdef) ?_ (fun q hq => by cases hq) fun _ => hPt⟩
  -- the alias: the load of `TABLES + 8` is region `12`'s base
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  show (Sym.load 8 8 8).eval _ = Env.base _ 12 + BitVec.ofInt 64 0
  have hbB : ((tab j b).envAt r.k g' st'.data).base 8 =
      addrOf gPowTablesLabel := by
    rw [Env.base_eq (n := 56) (show ((tab j b).regions g')[8]? = some (g' 23, 56) by
      rw [Cut.regions_get]; rfl), hk 23 (by omega), h23]
  rw [Env.base_eq (n := 48) (show ((tab j b).regions g')[12]? = some (g' 74, 48) by
    rw [Cut.regions_get]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hg74]
  show Env.load _ 8 8 8 = _
  rw [env_load, hbB]
  rfl

/-- **From `arm j`**: to the initializer's call (`TABLES` not built) or to `TABLES` built; the
`KECCAK` whose flags no word encodes is dead. -/
theorem arm_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (arm j) (PArm rt r pc j) g st) :
    Eventually (step1 Host.exe) (fun s' ↦ (∃ g', r.At S (ini j) (Pini rt r pc j) g' s') ∨
      ∃ b g', r.At S (tab j b) (Ptab rt r pc j) g' s') st := by
  have hpre := hr.2
  have hcore : Core rt r pc j g st.data := parm_iff.mp hA.p
  have hpc := hcore.1
  have htag := hcore.2.1
  have hj : j < 6 := htag ▸ opTag_lt _
  let E := (arm j).envAt r.k g st.data
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) rfl (by rfl)
  have hb8 : E.base 8 = addrOf gPowTablesLabel := base8 hA rfl rfl
  obtain ⟨lv, hw, hall⟩ := arm_ok hj
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, hc, hstop⟩ => ?_
  simp only [armLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hlf
  rcases hlf with ⟨hlf, hfl⟩ | ⟨⟨rfl, hst⟩, hrf⟩
  · have hfl' : j = 5 → flagsWord lf.conds ((lf.S.reg .r15).getD (.lit 0)) = true :=
      fun h => hfl.resolve_left (not_not.mpr h)
    have hot := arm_ot hr hS hA hcore hc hfl'
    have honce := once_eval E hb8
    rcases hlf with ⟨⟨hst, hon⟩, hok⟩ | ⟨⟨⟨hst, hon⟩, hok0⟩, hok1⟩
    · -- `TABLES` not built: the initializer's call
      have hw : writesWithin lf.S limF = true := edge_writes (by
        simp only [nextOk, Bool.and_eq_true] at hok
        exact hok.1.1)
      have hts := tables_leaf hpre hS hA rfl hm hw rfl
      have hn : wordOf st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := by
        have := (cond_of_mem hc hon).symm.trans honce
        have h' : ¬wordOf E.mem0 (addrOf gPowTablesLabel + 48#64) 4 = 0 := by simpa using this
        exact h'
      rw [hst] at hstop
      refine .done _ (.inl ⟨_, F_next (B := ini j) hr hS hA hcore rfl hm hstop hok (fresh2_none (le_of_eq rfl))
        (fun q hq => by cases hq) (fun q hq => by cases hq) fun hc' => ⟨⟨hc', (hot []).1.congr
          (fun s => by rw [List.append_nil]), ?_, fun h => absurd h (by decide)⟩, ?_⟩⟩)
      · simpa using (hot []).2
      · rw [wordOf_eq (d := st.data.dmem) fun i hi => by rw [Repr.addr_add]; exact hts _ (by omega)]
        exact hn
    · -- `TABLES` built
      have h0 : wordOf st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 := by
        have := (cond_of_mem hc hon).symm.trans honce
        have h' : wordOf E.mem0 (addrOf gPowTablesLabel + 48#64) 4 = 0 := by simpa using this
        exact h'
      have hbt : Built st.data := ⟨fun i hi => by
        rw [Repr.addr_add]
        exact (hcore.2.2.2.2.2.2.1.2.choose_spec.2.1.2.1) _ (by omega), h0⟩
      rw [hst] at hstop
      exact .done _ (.inr (to_tab hr hS hA ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩ hcore
        hbt hm hstop hok0 hok1 (by
          unfold sv
          rw [lookup_append_none (List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun he => by
            have := σArm_low j lf.S p hp; omega)]
          rfl)
        (fun p hp => (List.mem_append.mp hp).elim (fun h => by have := σArm_low j lf.S p h; omega)
          fun h => by obtain rfl := List.mem_singleton.mp h; decide) (hot σTab)))
  · -- a `KECCAK` whose flags no word encodes: dead
    exfalso
    generalize hp : r.prog[pc] = op at htag
    cases op with
    | keccak m tail b8 cap out x f =>
      have hop := instr_opAt hr hpc
      rw [hp] at hop
      obtain ⟨-, -, -, -, h35, ⟨-, -, -, -, h33, -⟩, -, -⟩ := hcore
      refine flags_refute (f := f) hrf (fun o v h => ?_) hc
      rw [instr_load hr hS hA rfl rfl rfl hpc h33 h35 (by have := vOf_lt h; omega), wordOf_one]
      exact congrArg _ (vOf_byte hop h)
    | _ => simp [opTag] at htag

/-- **The initializer's call**: back at `rin j`, `TABLES` built, or a stop entry. -/
theorem ini_step (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgi : GInitCall rt Sc) {pc j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S (ini j) (Pini rt r pc j) g st) :
    Eventually (step1 Host.exe) (fun s' ↦
      (∃ g', r.At S (rin j) (F rt r pc j (known0 j) true) g' s') ∨ AtAllocFailure s') st := by
  have hpre := hr.2
  have hS' : fsz ≤ S := by omega
  obtain ⟨⟨hcore, hop, htup, -⟩, hn⟩ := hA.p
  have hj : j < 6 := hcore.2.1 ▸ opTag_lt _
  obtain ⟨lv, hw, hall⟩ := ini_ok hj
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, _, hstop⟩ => ?_
  simp only [iniLeafOk, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨hst, hok⟩ := hlf
  have hw1 := callEdge_writes hok
  have hts := tables_leaf hpre hS' hA rfl hm hw1 rfl
  have hn' : wordOf s'.data.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := by
    rw [wordOf_eq (d := st.data.dmem) fun i hi => by rw [Repr.addr_add]; exact hts _ (by omega)]
    exact hn
  rw [hst] at hstop
  refine tab_call hr hS hA hcore ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩
    (st1 := s') (fun q b n hq hb => absurd (regions_lt (B := (ini j).toCut) hb) (by
      have : (ini j).rs.length = 12 := rfl
      omega)) hm hstop rfl hok (fun p hp => by cases hp) (Res := fun _ ↦ True)
    (fun σ hcp => ginit_call hgi hn' σ hcp) fun d2 hcore2 hb2 _ => ⟨hcore2,
      Opnds.congr hop fun s => gC_off (fun p hp => by cases hp) (fun p hp => by cases hp),
      fun op h i hi => by rw [gC_off (fun p hp => by cases hp) (fun p hp => by cases hp)]; exact htup op h i hi,
      fun _ => hb2⟩

/-- **Back from the initializer**: to `TABLES` built. -/
theorem rin_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (rin j) (F rt r pc j (known0 j) true) g st) :
    Eventually (step1 Host.exe) (fun s' ↦ ∃ b g', r.At S (tab j b) (Ptab rt r pc j) g' s') st := by
  obtain ⟨hcore, hop, htup, hbt⟩ := hA.p
  have hj : j < 6 := hcore.2.1 ▸ opTag_lt _
  obtain ⟨lv, hw, hall⟩ := rin_ok hj
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, _, hstop⟩ => ?_
  simp only [rinLeafOk, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨⟨hst, hok0⟩, hok1⟩ := hlf
  rw [hst] at hstop
  have hσ : ∀ q, q ≠ 74 → sv σTab q = .var q := fun q hq =>
    sv_of_none fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact Ne.symm hq
  exact .done _ (to_tab hr hS hA ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩ hcore
    (hbt rfl) hm hstop hok0 hok1 rfl (fun p hp => by obtain rfl := List.mem_singleton.mp hp; decide)
    ⟨Opnds.congr hop fun s => by
      show (sv σTab _).eval _ = _
      rw [hσ _ (by omega)]
      rfl,
    fun op h i hi => by
      have := known0_ge j i hi
      show (sv σTab _).eval _ = _
      rw [hσ _ (by omega)]
      exact htup op h i hi⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
