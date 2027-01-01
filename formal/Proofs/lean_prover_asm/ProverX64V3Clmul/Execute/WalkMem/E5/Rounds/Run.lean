module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.WalksH
public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.WalksM
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s inlined `keccak_f` on the machine (x86-64)

`rounds_run`: from directive 4237 of `walk::<Mem>` (after the lanes' push on `keccak_steps`), with
the lanes `a` in the frame's slots `752 + 8 i` and the round constants at their label
(`RoundsPre`), the machine reaches directive 4718 with the slots `keccakF1600 a`, RSP and the
direction flag kept, memory changed only in the frame's ranges `lim0` (`RoundsPost`).

The run, by its cuts (`Rounds.node`): `pre` (`pre_at`) and its walk to the loop's head
(`entry_next`), then from each cut the walk to the next, a round further (`round_next`), until the
last turn's second round leaves the loop (`exit_next`); `Cfg.spec` chains them by the rounds left
(`node_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Keccak.X64 ProverAsm.Runtime
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open ProverX64V3Clmul.Execute.ExecuteMem (code)
open ProverX64V3Clmul.Execute.WalkMem (jt)

@[expose] public section

/-- **At directive 4237**, the lanes `a`: the frame's 2696 bytes from `R - 8` and the round
constants' 192 data memory that does not wrap, apart; the constants in place; the lanes in the
slots `752 + 8 i`. -/
structure RoundsPre [Kraken.Labels] (m : MachineData) (a : KeccakState) : Prop where
  frame : Mapped m.dmem (rspOf m - 8#64) 2696
  frameNoWrap : NoWrap (rspOf m - 8#64) 2696
  rc : Mapped m.dmem ProverAsm.Statement.TranscriptTier.rcAddr 192
  rcNoWrap : NoWrap ProverAsm.Statement.TranscriptTier.rcAddr 192
  apart : Apart (rspOf m - 8#64) 2696 ProverAsm.Statement.TranscriptTier.rcAddr 192
  rcWords : ∀ i (h : i < keccakRC.length), WordAt m.dmem (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat
  lanes : ∀ i (h : i < 25), WordAt m.dmem (rspOf m - 8#64 + BitVec.ofNat 64 (760 + 8 * i)) 8 a[i].toNat

/-- The frame's bytes the loop writes, from the frame's base `b` (`R - 8`). -/
def Wr (b a : BitVec 64) : Prop := ∃ q ∈ lim0, b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2

/-- **At directive 4718**: RSP and the direction flag kept; the slots `752 + 8 i` hold
`keccakF1600 a`; memory changed only in the frame's ranges `lim0`, data memory kept. -/
def RoundsPost (m : MachineData) (a : KeccakState) (st : MachineState) : Prop :=
  rspOf st.data = rspOf m ∧ st.data.df = m.df ∧ Kept m.dmem st.data.dmem ∧
    SameOutside m.dmem st.data.dmem (Wr (rspOf m - 8#64)) ∧
    ∀ i (h : i < 25), WordAt st.data.dmem (rspOf m - 8#64 + BitVec.ofNat 64 (760 + 8 * i)) 8
      (keccakF1600 a)[i].toNat

end

/-! ## Rounds -/

public section

theorem keccakRC_length : keccakRC.length = 24 := rfl

theorem afterRounds_succ (a : KeccakState) {j : Nat} (hj : j < 24) :
    afterRounds a (j + 1) = roundLanes (afterRounds a j) (keccakRC.getD j 0) := by
  rw [afterRounds, afterRounds, List.take_add_one, List.foldl_append,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [keccakRC_length]; omega)]
  rfl

theorem afterRounds_24 (a : KeccakState) : afterRounds a 24 = keccakF1600 a := by
  rw [afterRounds, List.take_of_length_le (by rw [keccakRC_length]), keccakF1600_eq_foldl]

/-- A lane of `lanesG`. -/
theorem lanesG_get (g : Nat → BitVec 64) (i : Nat) (h : i < 25) :
    (lanesG g)[i] = UInt64.ofBitVec (g (20 + i)) := by
  simp [lanesG]

section
variable [Kraken.Labels] {E : Env}

theorem rel_lanesNF : ∀ i (h : i < 25), Rel E lanesNF[i] (lanesG E.vars)[i] := by
  intro i h
  simp only [lanesNF, lanesG, Vector.getElem_ofFn]
  rfl

/-- The model's round has, lane by lane, the round's value. -/
theorem rel_modelR {o : Nat} {rc : UInt64} (hrc : E.load 1 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) :
    ∀ i (h : i < 25), Rel E (modelR o).1[i] (roundLanes (lanesG E.vars) rc)[i] := by
  intro i h
  rw [modelR, ← round_nfOps_rc _ _ _ _ rc, ← round_u64_fst (lanesG E.vars) (lanesG E.vars) rc]
  refine round_rel (show Rel E (.atom (.load 1 o 8)) rc from hrc) rel_lanesNF (fun x hx ↦ ?_) i h
  rw [← hpar]
  simp only [parNF, parG, Vector.getElem_ofFn]
  rfl

/-- **A lane whose normal form is the model's round** has the round's value. -/
theorem lane_of_nf {o : Nat} {rc : UInt64} (hrc : E.load 1 o 8 = rc.toBitVec)
    (hpar : parG E.vars = parities u64Ops (lanesG E.vars)) {s : Sym} {i : Nat} (h : i < 25)
    (hnf : NF.beq (toNF s) (modelR o).1[i] = true) :
    s.eval E = (roundLanes (lanesG E.vars) rc)[i].toBitVec := by
  rw [← eval_toNF, NF.eq_of_beq hnf]
  exact rel_modelR hrc hpar i h

/-- **A round's edge, on values**: the lanes the substitution gives are a round further, its
parities theirs. -/
theorem lanes_round {σ : List (Nat × Sym)} {o : Nat} {rc : UInt64}
    (hrc : E.load 1 o 8 = rc.toBitVec) (hpar : parG E.vars = parities u64Ops (lanesG E.vars))
    (hnf : NfOk σ o) :
    lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc ∧
      parG (gOf σ E) = parities u64Ops (lanesG (gOf σ E)) := by
  have hl : lanesG (gOf σ E) = roundLanes (lanesG E.vars) rc := by
    apply Vector.ext
    intro i h
    simp only [lanesG, Vector.getElem_ofFn, gOf]
    rw [lane_of_nf hrc hpar h (hnf.1 i h)]
    rfl
  refine ⟨hl, ?_⟩
  rw [hl]
  apply Vector.ext
  intro x h
  simp only [parG, Vector.getElem_ofFn, gOf]
  rw [← eval_toNF, NF.eq_of_beq (hnf.2 x h), rel_parities E (rel_modelR hrc hpar) .zero x h]

/-- A load of region `r` whose bytes hold a word. -/
theorem load_of_word {r o n v : Nat} {b : BitVec 64} (hb : E.base r = b)
    (h : WordAt E.mem0 (b + BitVec.ofNat 64 o) n v) : E.load r o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

/-- **A round constant at its place**: the load of the `j`th word of region 1, the round
constants' words there. -/
theorem load_rc (hb : E.base 1 = ProverAsm.Statement.TranscriptTier.rcAddr)
    (hw : ∀ i (h : i < keccakRC.length), WordAt E.mem0 (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (8 * i)) 8
      keccakRC[i].toNat) {j : Nat} (hj : j < 24) :
    E.load 1 (8 * j) 8 = (keccakRC.getD j 0).toBitVec := by
  rw [load_of_word hb (hw j (by rw [keccakRC_length]; exact hj)),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [keccakRC_length]; exact hj),
    Option.getD_some]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- A ghost `σ` does not substitute is the source's. -/
theorem gOf_of_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) : gOf σ E j = E.vars j := by
  unfold gOf sv
  rw [h]
  rfl

/-- An edge keeps the fixed ghosts. -/
theorem gOf_low {σ : List (Nat × Sym)} {A B : Cut} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk σ A B p S lim = true) {j : Nat} (hj : j < 18) :
    gOf σ E j = E.vars j := by
  simp only [edgeOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hfx, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  unfold gOf
  rw [fixed_sv hfx hj]
  rfl

end

/-! ## The cuts' environments -/

theorem cut_regions {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).regions = [(g 17, 2696), (g 18, 192)] := by
  show c.regions g = _
  rw [Cut.regions, hc]
  rfl

theorem cut_base1 {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).base 1 = g 18 := by
  simp [Env.base, cut_regions hc]

/-- The frame's region of a cut, from `R - 8`. -/
theorem frame_reg {c : Cut} (hc : c.rs = cutRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} : (c.env g d ret).regions[0]? = some (g 17, 2696) := by
  rw [cut_regions hc]; rfl

/-- A cut's alias holds when ghost 18 is the round constants' address. -/
theorem alias_ok [Kraken.Labels] {c : Cut} (hrs : c.rs = cutRs) (hal : c.aliases = rcAlias)
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (h : g 18 = ProverAsm.Statement.TranscriptTier.rcAddr) :
    ∀ q ∈ c.aliases, q.1.eval (c.env g d ret) =
      (c.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp only [rcAlias, List.mem_singleton] at hq
  subst hq
  show ProverAsm.Statement.TranscriptTier.rcAddr = _ + BitVec.ofInt 64 0
  rw [cut_base1 hrs, h, BitVec.ofInt_ofNat, BitVec.add_zero]

/-- A write of a walk within `lim0` is in `Xr`. -/
theorem xr_of_lim {c : Cut} (hc : c.rs = cutRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {a : BitVec 64}
    (ha : Xr g a ∨ InLim (c.env g d ret) lim0 a) : Xr g' a := by
  unfold Xr
  rw [h17]
  rcases ha with ha | ⟨q, hq, b, sz, hb, h1, h2⟩
  · exact ha
  · have hq0 : q.1 = 0 := by
      simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    rw [hq0, frame_reg hc, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact ⟨q, hq, h1, h2⟩

/-- The slots' words of a cut with the lanes in their slots. -/
theorem slot_words {i : Nat} {P : List Reg64} {w : Write} (hw : w ∈ (mkCut i slotLoc P none).words) :
    ∃ j < 25, w = ⟨0, 760 + 8 * j, 8, .var (20 + j)⟩ := by
  simp only [mkCut, slotLoc, Option.map_none, Option.getD_none, List.nil_append,
    List.mem_filterMap, List.mem_map, List.mem_range] at hw
  obtain ⟨p, ⟨j, hj, rfl⟩, hp⟩ := hw
  exact ⟨j, hj, (Option.some.inj hp).symm⟩

theorem mem_slot_words {i : Nat} {P : List Reg64} {j : Nat} (hj : j < 25) :
    (⟨0, 760 + 8 * j, 8, .var (20 + j)⟩ : Write) ∈ (mkCut i slotLoc P none).words := by
  simp only [mkCut, slotLoc, Option.map_none, Option.getD_none, List.nil_append,
    List.mem_filterMap, List.mem_map, List.mem_range]
  exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩

theorem pre_regs : pre.regs = [(.rsp, .ptr 0 8)] := rfl

theorem post_rsp : post.S.reg .rsp = some (.ptr 0 8) := rfl

/-! ## The machine -/

section
variable [Host] {k : Nat} {m0 : MachineData} {a : KeccakState} {df : Bool}

/-- The frame's region of a cut's environment. -/
theorem frame_regAt {c : Cut} (hc : c.rs = cutRs) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (g 17, 2696) :=
  frame_reg hc

/-- The round constants stay: the loop writes only the frame's ranges `lim0`. -/
theorem rc_kept (hpre : RoundsPre m0 a) {d : DataMem} {g : Nat → BitVec 64}
    (hf : Fixed m0 8 g) (hfr : SameOutside m0.dmem d (Xr g)) :
    ∀ i (h : i < keccakRC.length), WordAt d (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat := by
  intro i h
  refine (hpre.rcWords i h).of_agree fun t ht ↦ hfr _ ?_
  rintro ⟨q, hq, h1, h2⟩
  have h17 : g 17 = rspOf m0 - 8#64 := hf.base_eq
  have hlim : q.2.2 ≤ 2696 := by
    simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide
  have hi : 8 * i + t < 192 := by rw [keccakRC_length] at h; omega
  have hnw := hpre.rcNoWrap
  unfold NoWrap at hnw
  have hp : (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t).toNat = ProverAsm.Statement.TranscriptTier.rcAddr.toNat + (8 * i + t) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hap := hpre.apart
  unfold Apart at hap
  rw [h17] at h1 h2
  omega

/-- The ghosts at `pre`: the fixed ones, the round constants' address, the lanes. -/
def g0 [Kraken.Labels] (m : MachineData) (a : KeccakState) (j : Nat) : BitVec 64 :=
  if j = 18 then ProverAsm.Statement.TranscriptTier.rcAddr else if h : 20 ≤ j ∧ j < 45 then (a[j - 20]'(by omega)).toBitVec
  else fixedG m 8 j

/-- **The loop's entry**: the state at directive 4237 is at `pre`. -/
theorem pre_at (hpre : RoundsPre m0 a) :
    At k m0 8 pre Xr (PreFact a m0.df) (g0 m0 a) ⟨m0, Host.addrOf (k + 4237)⟩ := by
  have h17 : g0 m0 a 17 = rspOf m0 - 8#64 := rfl
  have h18 : g0 m0 a 18 = ProverAsm.Statement.TranscriptTier.rcAddr := rfl
  have hfx : Fixed m0 8 (fixedG m0 8) := ⟨fixedG_reg m0 8, rfl, BitVec.sub_add_cancel _ _⟩
  have hreg : ∀ {r b n}, (pre.envAt k (g0 m0 a) m0).regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - 8#64 ∧ n = 2696) ∨ (r = 1 ∧ b = ProverAsm.Statement.TranscriptTier.rcAddr ∧ n = 192) := by
    intro r b n h
    rw [Cut.envAt, cut_regions (c := pre) rfl] at h
    match r, h with
    | 0, h => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
              exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | 1, h => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at h
              exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
    | r + 2, h => simp at h
  have hlane : ∀ j (hj : j < 25), g0 m0 a (20 + j) = a[j].toBitVec := by
    intro j hj
    unfold g0
    split_ifs with h1 h2
    · omega
    · simp only [Nat.add_sub_cancel_left]
    · omega
  refine ⟨rfl, hfx.of_low fun j hj ↦ ?_, ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_,
      fun r r' b b' n n' _ hne h h' ↦ ?_⟩, Cut.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
      (alias_ok rfl rfl h18) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp),
    Kept.refl _, SameOutside.refl _ _, h18, ?_, rfl⟩
  · unfold g0
    split_ifs with h1 h2
    · omega
    · omega
    · rfl
  · rcases hreg h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hpre.frameNoWrap
    · exact hpre.rcNoWrap
  · rcases hreg h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hpre.frame i hi
    · exact hpre.rc i hi
  · have hap := hpre.apart
    unfold Apart at hap
    rcases hreg h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hreg h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact hap
    · exact hap.symm
    · exact absurd rfl hne
  · rw [pre_regs, List.mem_singleton] at hp
    subst hp
    show rspOf m0 = (Sym.ptr 0 ((8 : Nat) : Int)).eval _
    rw [eval_ptr (b := g0 m0 a 17) (sz := 2696) (frame_reg (c := pre) rfl) 8, h17,
      BitVec.sub_add_cancel]
  · obtain ⟨j, hj, rfl⟩ := slot_words hw
    show m0.dmem.get? ((pre.envAt k (g0 m0 a) m0).base 0 + BitVec.ofNat 64 (760 + 8 * j + i)) =
      some (byteOf (g0 m0 a (20 + j)) i)
    rw [Env.base_eq (frame_regAt (c := pre) rfl), h17, hlane j hj, BitVec.ofNat_add (760 + 8 * j) i,
      ← BitVec.add_assoc, ProverX64V3Clmul.Hints.get?_of_wordAt (hpre.lanes j hj) hi,
      ProverX64V3Clmul.Hints.byteOf_eq']
    rfl
  · apply Vector.ext
    intro j hj
    rw [lanesG_get _ j hj, hlane j hj]

/-- **A round's edge**: a walk's leaf from the cut after `j` rounds is the next cut, a round
further. -/
theorem round_next (hpre : RoundsPre m0 a) {A B : Cut} {j : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At k m0 8 A Xr (Fact a df j) g st) (hAr : A.rs = cutRs)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hBr : B.rs = cutRs) (hBa : B.aliases = rcAlias)
    (hBb : B.bounds = []) {σ : List (Nat × Sym)} (hok : EdgeChk σ A B S (8 * j))
    (hj : j + 1 < 24) :
    At k m0 8 B Xr (Fact a df (j + 1)) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hj24, h18, hl, hpar, hdf⟩ := hA.p
  have hrc : (A.envAt k g st.data).load 1 (8 * j) 8 = (keccakRC.getD j 0).toBitVec :=
    load_rc ((cut_base1 hAr g st.data _).trans h18) (rc_kept hpre hA.fixed hA.frame) hj24
  obtain ⟨hl', hp'⟩ := lanes_round hrc hpar hok.2.2
  have h18' : gOf σ (A.envAt k g st.data) 18 = g 18 := gOf_of_none hok.2.1
  refine hA.next hm hpc hok.1 (fresh_none (by rw [hBr]; decide))
    (alias_ok hBr hBa (h18'.trans h18)) (fun q hq ↦ by rw [hBb] at hq; cases hq)
    (fun x hx ↦ xr_of_lim hAr (gOf_low hok.1 (by decide)) hx)
    ⟨hj, h18'.trans h18, ?_, hp', hm.df.trans hdf⟩
  rw [hl', show lanesG (A.envAt k g st.data).vars = afterRounds a j from hl,
    afterRounds_succ a hj24]

/-- **The loop's entry edge**: the walk's leaf from `pre` is the loop's head before the first
round. -/
theorem entry_next {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At k m0 8 pre Xr (PreFact a df) g st) {S : SState}
    (hm : Match (pre.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 4303))
    {σ : List (Nat × Sym)} (hok : EntryChk σ S) :
    At k m0 8 (head 0) Xr (Fact a df 0) (gOf σ (pre.envAt k g st.data)) st' := by
  obtain ⟨h18, hl, hdf⟩ := hA.p
  have h18' : gOf σ (pre.envAt k g st.data) 18 = g 18 := gOf_of_none hok.2.1
  have hl' : lanesG (gOf σ (pre.envAt k g st.data)) = lanesG g := by
    apply Vector.ext
    intro i h
    simp only [lanesG, Vector.getElem_ofFn, gOf]
    rw [hok.2.2.1 i h]
    rfl
  refine hA.next (B := head 0) hm hpc hok.1 (fresh_none (Nat.le_of_eq rfl))
    (alias_ok (c := head 0) rfl rfl (h18'.trans h18)) (fun q hq ↦ by cases hq)
    (fun x hx ↦ xr_of_lim (c := pre) rfl (gOf_low hok.1 (by decide)) hx)
    ⟨by decide, h18'.trans h18, by rw [hl', hl]; rfl, ?_, hm.df.trans hdf⟩
  rw [hl']
  apply Vector.ext
  intro x h
  have hr : Rel (pre.envAt k g st.data) (parities (nfOps .zero) lanesNF)[x]
      (parities u64Ops (lanesG g))[x] := rel_parities (pre.envAt k g st.data) rel_lanesNF .zero x h
  simp only [parG, Vector.getElem_ofFn, gOf]
  rw [← eval_toNF, NF.eq_of_beq (hok.2.2.2 x h), hr]

/-- **The loop's exit edge**: the last walk's leaf is after the loop, the lanes Keccak-f[1600]
of `a`. -/
theorem exit_next (hpre : RoundsPre m0 a) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At k m0 8 (mid 11) Xr (Fact a df 23) g st) {S : SState}
    (hm : Match ((mid 11).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 4718))
    {σ : List (Nat × Sym)} (hok : ExitChk σ S) :
    At k m0 8 post Xr (PostFact a df) (gOf σ ((mid 11).envAt k g st.data)) st' := by
  obtain ⟨-, h18, hl, hpar, hdf⟩ := hA.p
  have hrc : ((mid 11).envAt k g st.data).load 1 184 8 = (keccakRC.getD 23 0).toBitVec :=
    load_rc ((cut_base1 (c := mid 11) rfl g st.data _).trans h18)
      (rc_kept hpre hA.fixed hA.frame) (j := 23) (by decide)
  have h18' : gOf σ ((mid 11).envAt k g st.data) 18 = g 18 := gOf_of_none hok.2.1
  refine hA.next (B := post) hm hpc hok.1 (fresh_none (Nat.le_of_eq rfl))
    (alias_ok (c := post) rfl rfl (h18'.trans h18)) (fun q hq ↦ by cases hq)
    (fun x hx ↦ xr_of_lim (c := mid 11) rfl (gOf_low hok.1 (by decide)) hx) ⟨?_, hm.df.trans hdf⟩
  have hl' : lanesG (gOf σ ((mid 11).envAt k g st.data)) =
      roundLanes (lanesG ((mid 11).envAt k g st.data).vars) (keccakRC.getD 23 0) := by
    apply Vector.ext
    intro i h
    simp only [lanesG, Vector.getElem_ofFn, gOf]
    rw [lane_of_nf hrc hpar h (hok.2.2 i h)]
    rfl
  rw [hl', show lanesG ((mid 11).envAt k g st.data).vars = afterRounds a 23 from hl,
    ← afterRounds_succ a (j := 23) (by decide)]
  exact afterRounds_24 a

/-- **From each cut**, the next one, a round further, or after the loop. -/
theorem node_step (hp : Placed code k) (hpre : RoundsPre m0 a) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At k m0 8 (node j) Xr (Fact a df j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At k m0 8 post Xr (PostFact a df) g' st') ∨
      ∃ j' g', At k m0 8 (node j') Xr (Fact a df j') g' st' ∧ 24 - j' < 24 - j) st := by
  have hj := hA.p.1
  obtain ⟨kk, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hn : node (2 * kk) = head kk := by
      simp only [node, show 2 * kk % 2 = 0 by omega, show 2 * kk / 2 = kk by omega, ↓reduceIte]
    have hn' : node (2 * kk + 1) = mid kk := by
      simp only [node, show (2 * kk + 1) % 2 = 1 by omega, show (2 * kk + 1) / 2 = kk by omega,
        Nat.one_ne_zero, ↓reduceIte]
    rw [hn] at hA
    have hk : kk < 12 := by omega
    refine At.walk hp hA (runH kk hk) ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have h := round_next (B := mid kk) hpre hA rfl hm hpc rfl rfl rfl (chkH kk hk) (by omega)
    rw [← hn'] at h
    exact .done _ (.inr ⟨_, _, h, by omega⟩)
  · have hn : node (2 * kk + 1) = mid kk := by
      simp only [node, show (2 * kk + 1) % 2 = 1 by omega, show (2 * kk + 1) / 2 = kk by omega,
        Nat.one_ne_zero, ↓reduceIte]
    rw [hn] at hA
    have hk : kk < 12 := by omega
    have hw := runM kk hk
    by_cases h11 : kk < 11
    · simp only [h11, ↓reduceIte] at hw
      have hn' : node (2 * kk + 1 + 1) = head (kk + 1) := by
        simp only [node, show (2 * kk + 1 + 1) % 2 = 0 by omega,
          show (2 * kk + 1 + 1) / 2 = kk + 1 by omega, ↓reduceIte]
      refine At.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
      have h := round_next (B := head (kk + 1)) hpre hA rfl hm hpc rfl rfl rfl (chkM kk h11) (by omega)
      rw [← hn'] at h
      exact .done _ (.inr ⟨_, _, h, by omega⟩)
    · obtain rfl : kk = 11 := by omega
      simp only [show ¬(11 < 11) by decide, ↓reduceIte] at hw
      exact At.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _
        (.inl ⟨_, exit_next hpre hA hm hpc chkX⟩), trivial⟩

/-- **After the loop**: what `post` gives. -/
theorem post_out {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m0 8 post Xr (PostFact a m0.df) g st) :
    st.pc = Host.addrOf (k + 4718) ∧ RoundsPost m0 a st := by
  obtain ⟨hl, hdf⟩ := hA.p
  have h17 : g 17 = rspOf m0 - 8#64 := hA.fixed.base_eq
  refine ⟨hA.pc, ?_, hdf, hA.kept, hA.frame.mono fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ post_rsp]
    show (Sym.ptr 0 ((8 : Nat) : Int)).eval _ = _
    rw [eval_ptr (b := g 17) (sz := 2696) (frame_regAt (c := post) rfl) 8, h17,
      BitVec.sub_add_cancel]
  · unfold Xr at hx
    rw [h17] at hx
    exact hx
  · have hv : (keccakF1600 a)[i].toNat = (g (20 + i)).toNat := by
      rw [← hl, lanesG_get g i hi]
      rfl
    rw [hv, ← h17]
    refine ProverX64V3Clmul.Hints.wordAt_of_kword fun t ht ↦ ?_
    simp only [List.length_map, List.length_range] at ht
    have := hA.m.known _ (mem_slot_words (i := 4718) (P := []) hi) t ht
    rw [Env.base_eq (frame_regAt (c := post) rfl), BitVec.ofNat_add (n := 64) (760 + 8 * i) t,
      ← BitVec.add_assoc] at this
    simp only [List.getElem_map, List.getElem_range]
    exact this

/-- **At the first round** (4303): RSP and the direction flag kept, memory changed only in the frame's ranges `lim0`. -/
def RoundsHead (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4303) ∧ rspOf st.data = rspOf m ∧ st.data.df = m.df ∧ Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (Wr (rspOf m - 8#64))

theorem head_out {g : Nat → BitVec 64} {st : MachineState} (hA : At k m0 8 (head 0) Xr (Fact a m0.df 0) g st) : RoundsHead (k := k) m0 st := by
  obtain ⟨-, -, -, -, hdf⟩ := hA.p
  have h17 : g 17 = rspOf m0 - 8#64 := hA.fixed.base_eq
  refine ⟨hA.pc, ?_, hdf, hA.kept, hA.frame.mono fun x hx ↦ ?_⟩
  · show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ (show (head 0).S.reg .rsp = some (.ptr 0 8) from rfl)]
    show (Sym.ptr 0 ((8 : Nat) : Int)).eval _ = _
    rw [eval_ptr (b := g 17) (sz := 2696) (frame_regAt (c := head 0) rfl) 8, h17,
      BitVec.sub_add_cancel]
  · unfold Xr at hx
    rw [h17] at hx
    exact hx

/-- **`walk::<Mem>`'s inlined `keccak_f`**: from directive 4237 in `RoundsPre`, the machine
reaches the first round (4303, `RoundsHead`), and from there directive 4718 in `RoundsPost`. -/
theorem rounds_cut (hp : Placed code k) (hpre : RoundsPre m0 a) :
    Eventually (step1 Host.exe) (fun b ↦ RoundsHead (k := k) m0 b ∧
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 4718) ∧ RoundsPost m0 a st) b)
      ⟨m0, Host.addrOf (k + 4237)⟩ := by
  have hA := pre_at (k := k) hpre
  refine At.walk hp hA runE ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0 := entry_next hA hm hpc chkE
  refine .done _ ⟨head_out h0, (Cfg.spec (node := node) (X := fun _ ↦ Xr) (fact := Fact a m0.df)
    (μ := fun j _ _ ↦ 24 - j) (j := 0) (node_step hp hpre) h0).mono ?_⟩
  rintro st'' ⟨g', h⟩
  exact post_out h

/-- The run to directive 4718. -/
theorem rounds_run (hp : Placed code k) (hpre : RoundsPre m0 a) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 4718) ∧ RoundsPost m0 a st)
      ⟨m0, Host.addrOf (k + 4237)⟩ :=
  (rounds_cut hp hpre).bind fun _ h ↦ h.2

end

end

#guard_axioms rounds_run

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
