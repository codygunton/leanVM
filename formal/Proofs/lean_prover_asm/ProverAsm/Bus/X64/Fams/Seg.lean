module

public import ProverAsm.Bus.X64.Fams.Fold
public import ProverAsm.Commit.X64.Merkle.Eval
public meta import ProverAsm.Bus.X64.Fams.Fold
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the fold's segments

The fold walks the task's rows segment by segment, each a run of the identity's or a gap between
runs, cut at the end of the rows. From the head `h` (`h_step`): the run kept (R13) or the next one
(RDI) read (`rr`), or none left, the rest of the rows a gap (`sg`). From the run read (`rr_step`):
the segment the run holds from the row, or the gap to its start (`sg`). From a segment done (`nx`,
`nx_step`): the head at the segment's end, or the message part past the rows' end.

The flags: RDX's bit 0 at the head (the run kept, `kp`), DL at a segment (the identity holds it,
`idf`), SIL the next head's keep flag, stored at the local area's 352 between.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup add_toNat Ahead next_none next_in next_gap ahead_in
  ahead_gap ahead_none)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64 and64)
open ProverAsm.Bus.X64.FoldWindow (sorted_lt)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

sym_walk wH := run code jumpTargets cuts h.i h.S
sym_walk wRr := run code jumpTargets cuts rr.i rr.S
sym_walk wNx := run code jumpTargets cuts nx.i nx.S

@[expose] public section

/-! ## The edges -/

/-- SIL set: the next head keeps the run. -/
def setSil : Sym := .bin .merge .W8 (.reg .rsi) (.lit 1)

/-- The run fetched at the head: RDI's, or none at the runs' end. -/
def r13S : Sym := .ite (.not (.cmp .eq .W64 (.var 43) (.var 46))) (.var 43) (.lit 0)

/-- RDI past the run fetched. -/
def adv43 : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0)
    (.ite (.not (.cmp .eq .W64 (.var 43) (.var 46))) (.lit 1) (.lit 0))) (.lit 4)) (.var 43)

/-- The segment's end: the rows' end or `x`, the smaller. -/
def minS (x : Sym) : Sym := .ite (.cmp .ult .W64 (.var 33) x) (.var 33) x

def σHs0 : List (Nat × Sym) := [(51, .var 33), (41, .lit 0), (48, setSil)]
def σHr1 : List (Nat × Sym) := [(48, setSil)]
def σHs2 : List (Nat × Sym) := [(43, adv43), (42, r13S), (51, .var 33), (41, .lit 0), (48, setSil)]
def σHr3 : List (Nat × Sym) := [(43, adv43), (48, setSil), (42, r13S)]
def σRs0 : List (Nat × Sym) :=
  [(42, .ptr 17 0), (51, minS (.load 17 8 8)), (41, .bin .merge .W8 (.reg .rdx) (.lit 1)), (48, .lit 0)]
def σRs1 : List (Nat × Sym) := [(42, .ptr 17 0), (51, minS (.load 17 0 8)), (41, .lit 0)]

theorem eHs0 : edgeOk2 σHs0 h sg 17 wH.S0 limF = true := by decide +kernel
theorem eHr1 : edgeOk2 σHr1 h rr 17 wH.S1 limF = true := by decide +kernel
theorem eHs2 : edgeOk2 σHs2 h sg 17 wH.S2 limF = true := by decide +kernel
theorem eHr3 : edgeOk2 σHr3 h rr 17 wH.S3 limF = true := by decide +kernel
theorem eRs0 : edgeOk2 σRs0 rr sg 17 wRr.S0 limF = true := by decide +kernel
theorem eRs1 : edgeOk2 σRs1 rr sg 17 wRr.S1 limF = true := by decide +kernel
theorem eNm : edgeOk2 [] nx ms 17 wNx.S0 limF = true := by decide +kernel
theorem eNh : edgeOk2 [] nx h 17 wNx.S0 limF = true := by decide +kernel

theorem rr_kinds : kindsOk rr (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem sg_kinds : kindsOk sg (ksL 712) 17 = true := by decide +kernel
theorem nx_kinds : kindsOk nx (ksL 712) 17 = true := by decide +kernel

/-! ## The flags -/

/-- The head's test of the keep flag (`testb $1, %dl`). -/
theorem kp_eval (x : BitVec 64) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x 1#64) 0#64) = x.getLsbD 0 := by
  simp only [CmpOp.apply, BinOp.apply, NativeRustcX64.Sym.low, ext]
  rw [show x.getLsbD 0 = (x.setWidth 8).getLsbD 0 by simp]
  generalize x.setWidth 8 = b
  revert b
  decide

theorem kp_set (y : BitVec 64) : (BinOp.apply .merge .W8 y 1#64).getLsbD 0 = true := by
  rw [show (BinOp.apply .merge .W8 y 1#64).getLsbD 0 = (low .W8 (BinOp.apply .merge .W8 y 1#64)).getLsbD 0 by
    simp [NativeRustcX64.Sym.low]]
  simp only [BinOp.apply, ProverAsm.Commit.X64.Merkle.low8_replaceLow]
  decide

/-- A segment's identity flag (`testb %dl, %dl`): DL not zero. -/
def idf (x : BitVec 64) : Bool := !CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) 0#64

theorem idf_zero : idf 0#64 = false := by decide

theorem idf_set (y : BitVec 64) : idf (BinOp.apply .merge .W8 y 1#64) = true := by
  have e : low .W8 (BinOp.apply .merge .W8 y 1#64) = 1#8 := by
    simp only [BinOp.apply, ProverAsm.Commit.X64.Merkle.low8_replaceLow]; rfl
  simp only [idf, CmpOp.apply, BinOp.apply] at e ⊢
  simp only [NativeRustcX64.Sym.low] at e ⊢
  rw [e]
  decide

theorem adv_one : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 0#64 1#64) 4#64 = 16#64 := by decide
theorem adv_zero : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 0#64 0#64) 4#64 = 0#64 := by decide

end

/-! ## The invariants -/

@[expose] public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The run read (`rr`): the row `pos` (ghost 40), run `κ` at R13 (ghost 42, region 17), RDI past
it, the next head to keep it (SIL, ghost 48). -/
def RQ (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  32 * index ≤ (g 40).toNat ∧ (g 40).toNat < (g 33).toNat ∧ (g 48).getLsbD 0 = true ∧
    ∃ κ, κ < identity.length ∧ Ahead identity (g 40).toNat κ ∧
      g 42 = runsP m0 + BitVec.ofNat 64 (16 * κ) ∧ g 43 = runsP m0 + BitVec.ofNat 64 (16 * (κ + 1))

/-- A segment (`sg`): the rows `pos .. seg` (ghosts 40, 51), the identity's (DL, ghost 41) or not;
the runs read from `seg` on, kept by SIL (48). -/
def GQ (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  32 * index ≤ (g 40).toNat ∧ (g 40).toNat < (g 51).toNat ∧ (g 51).toNat ≤ (g 33).toNat ∧
    (∀ row, (g 40).toNat ≤ row → row < (g 51).toNat → (Covered identity row ↔ idf (g 41) = true)) ∧
    ((g 51).toNat < (g 33).toNat → RunsAt identity m0 g (g 51).toNat ((g 48).getLsbD 0))

/-- A segment done (`nx`): the row `pos` (ghost 40), the runs read from it, kept by the word at 352
(41). -/
def NQ (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  32 * index ≤ (g 40).toNat ∧ (g 40).toNat ≤ (g 33).toNat ∧
    ((g 40).toNat < (g 33).toNat → RunsAt identity m0 g (g 40).toNat ((g 41).getLsbD 0))

/-- The stage written up to the row `pos` (ghost 40). -/
def WQ (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  StageAt d.dmem (stg g) (4 * ((g 40).toNat - 32 * index)) (stageVal values r identity index)

/-- The fold's facts at a cut: `Bs`, the task's, the addresses, `Q`. -/
abbrev FoldP (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S : Nat) (m0 : MachineData)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧ TQ pairs rows index m0 g ∧
    FA identity index m0 g ∧ Q g d

omit [Host] in
/-- The task's facts and the fold's addresses, kept by an edge that sets none of their ghosts. -/
theorem tqfa_keep {σ : List (Nat × Sym)} {env : Env} [Kraken.Labels] {g : Nat → BitVec 64} (hv : env.vars = g)
    (h : [22, 32, 33, 44, 45, 46, 60, 63, 64].all (fun j => σ.lookup j == none) = true)
    (tq : TQ pairs rows index m0 g) (fa : FA identity index m0 g) :
    TQ pairs rows index m0 (gOf σ env) ∧ FA identity index m0 (gOf σ env) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨k22, k32, k33, k44, k45, k46, k60, k63, k64⟩ := h
  have e : ∀ j, σ.lookup j = none → gOf σ env j = g j := fun j hj => by rw [gOf_keep hj, hv]
  have es : stg (gOf σ env) = stg g := by rw [stg, stg, e 22 k22]
  refine ⟨?_, ?_⟩
  · rw [TQ, e 32 k32, e 33 k33, e 60 k60]; exact tq
  · exact ⟨by rw [e 44 k44, es]; exact fa.g44, by rw [e 45 k45, e 44 k44]; exact fa.g45,
      by rw [e 46 k46]; exact fa.g46, by rw [e 63 k63]; exact fa.g63, by rw [e 64 k64]; exact fa.g64⟩

/-- The runs' addresses: run `κ`'s not zero, not wrapping, not the end's. -/
theorem runs_addr (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {κ : Nat}
    (hκ : κ < identity.length) :
    (runsP m0 + BitVec.ofNat 64 (16 * κ)).toNat = (runsP m0).toNat + 16 * κ ∧
      runsP m0 + BitVec.ofNat 64 (16 * κ) ≠ 0#64 ∧
      runsP m0 + BitVec.ofNat 64 (16 * κ) ≠ runsP m0 + BitVec.ofNat 64 (16 * identity.length) := by
  obtain ⟨-, -, -, -, ⟨cap, -, -, -, -, -, hne, -⟩, hr, -, -⟩ := env_parts hpre
  have hnw := hr.1
  unfold NoWrap at hnw
  have h0 : 0 < (runsP m0).toNat := by
    rcases Nat.eq_zero_or_pos (runsP m0).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
    · exact h
  have ht := toNat_add_ofNat (runsP m0) (16 * κ) (by omega)
  refine ⟨ht, fun h => ?_, fun h => ?_⟩
  · have := congrArg BitVec.toNat h
    rw [ht] at this
    simp at this
    omega
  · have h2 : BitVec.ofNat 64 (16 * κ) = BitVec.ofNat 64 (16 * identity.length) := by
      have := congrArg (fun x => x - runsP m0) h
      simpa only [BitVec.add_comm (runsP m0), BitVec.add_sub_cancel] using this
    have := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The stage kept along a leaf that writes only the local area's first 712 bytes. -/
theorem wq_keep (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A B : Cut2} {locA : Nat} (hAr : A.rs.take 17 = baseRs locA) {g : Nat → BitVec 64} {st st' : MachineState}
    (hwf : (A.envAt k g st.data).WFRo) (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 17 Sy limF = true) (hk22 : σ.lookup 22 = none) {n : Nat} {val : Nat → E}
    (hs : StageAt st.data.dmem (stg g) n val) : StageAt st'.data.dmem (stg (gOf σ (A.envAt k g st.data))) n val := by
  have e22 : stg (gOf σ (A.envAt k g st.data)) = stg g := by rw [stg, stg, gOf_keep hk22]; rfl
  rw [e22]
  exact stage_keep (hm.sameOutside_within hwf (writesWithin_of hok)) hs (stage_not_limF (k := k) hpre hS hAr hf h22)

/-- Run `j`'s start, loaded at offset 0 of a region at run `j`. -/
theorem start_load (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {env : Env}
    (h0 : env.mem0 = d.dmem) {rr j : Nat} (hj : j < identity.length)
    (hb : env.base rr = runsP m0 + BitVec.ofNat 64 (16 * j)) :
    env.load rr 0 8 = BitVec.ofNat 64 identity[j].1 := by
  obtain ⟨-, -, -, -, -, hr, -, hwp⟩ := env_parts hpre
  refine load_inp hpre hS hB h0 (a := off (runsP m0) (16 * j)) ?_ (within_sub hwp (by omega)) (hr.2 j hj).1
  rw [hb, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
/-- The cond of a head's leaf on R13 (`testq %r13, %r13`). -/
theorem zero_cond {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true) :
    x = 0#64 := by
  rw [and64, eq64] at h; exact beq_iff_eq.mp h

omit [Host] in
theorem nzero_cond {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false) :
    x ≠ 0#64 := by
  rw [and64, eq64] at h; exact fun e => by simp [e] at h

/-- **From the fold's head**: the run kept or fetched read (`rr`), or none left, the rows to their
end a gap (`sg`). -/
theorem h_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) h
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (HQ values r identity index m0)) g st) :
    Eventually C.tr (fun st' => ∃ g', g' 40 = g 40 ∧ (
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) rr
        (FoldP pairs rows identity values r identityPairs eq dst index S m0
          (fun g d => RQ identity index m0 g ∧ WQ values r identity index g d)) g' st' ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) sg
        (FoldP pairs rows identity values r identityPairs eq dst index S m0
          (fun g d => GQ identity index m0 g ∧ WQ values r identity index g d)) g' st')) st := by
  obtain ⟨hB, tq, fa, h32, hlt, runs, hst⟩ := hA.p
  have hf := hA.fixed
  let env := h.envAt k g st.data
  have hv : env.vars = g := rfl
  obtain ⟨κ, hah, hk0, hk1⟩ := runs
  have wq : ∀ {σ : List (Nat × Sym)} {B : Cut2} {Sy : SState} {st' : MachineState},
      Match env Sy st'.data → edgeOk2 σ h B 17 Sy limF = true → σ.lookup 22 = none → σ.lookup 40 = none →
      WQ values r identity index (gOf σ env) st'.data := fun {σ B Sy st'} hm hok h22 h40 => by
    have := wq_keep (k := k) hpre hS (A := h) rfl hA.wf hf hB.g22 hm hok h22 hst
    rw [WQ, gOf_keep h40]; exact this
  -- no run left: the rows to their end a gap
  have gap : ∀ {σ : List (Nat × Sym)} {Sy : SState} {st' : MachineState}, κ = identity.length →
      Match env Sy st'.data → st'.pc = Host.addrOf (k + sg.i) → edgeOk2 σ h sg 17 Sy limF = true →
      [22, 32, 33, 44, 45, 46, 60, 63, 64].all (fun j => σ.lookup j == none) = true →
      (List.range 14).all (fun j => σ.lookup (18 + j) == none) = true →
      σ.lookup 40 = none → σ.lookup 51 = some (.var 33) → σ.lookup 41 = some (.lit 0) →
      (h.dirty ++ limF).all (covered σ [] h sg) = true →
      ∃ g', g' 40 = g 40 ∧ At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) sg
        (FoldP pairs rows identity values r identityPairs eq dst index S m0
          (fun g d => GQ identity index m0 g ∧ WQ values r identity index g d)) g' st' :=
    fun {σ Sy st'} hκ hm hpc hok hkeep hk18 h40 h51 h41 hcov => by
      obtain ⟨tq', fa'⟩ := tqfa_keep hv hkeep tq fa
      have hk' := hkeep
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk'
      have e40 : gOf σ env 40 = g 40 := by rw [gOf_keep h40]; rfl
      have e33 : gOf σ env 33 = g 33 := by rw [gOf_keep hk'.2.2.1]; rfl
      have e51 : gOf σ env 51 = g 33 := by rw [gOf_lookup h51]; rfl
      have e41 : gOf σ env 41 = 0#64 := by rw [gOf_lookup h41]; rfl
      subst hκ
      refine ⟨_, e40, fstep hpre hS hA (fun h => h.1) (A := h) (B := sg) (locA := 712) (locB := 712) rfl rfl
        ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
        hk18 (by decide) hcov (ksL 712) sg_kinds rfl
        (fun j b len hj hh => absurd (no_new (B := sg) rfl hj hh) id)
        (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
        ⟨tq', fa', ⟨?_, ?_, ?_, ?_, ?_⟩, wq hm hok hk'.1 h40⟩⟩
      · rw [e40]; exact h32
      · rw [e40, e51]; exact hlt
      · rw [e51, e33]
      · intro row h1 h2
        rw [e41, idf_zero]
        rw [e40] at h1
        simp only [Bool.false_eq_true, iff_false]
        exact next_none hah h1
      · intro h; rw [e51, e33] at h; exact absurd h (Nat.lt_irrefl _)
  have hs := hpre.2.2.2.2.1
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := cuts) (jt := jumpTargets) wH ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- kept, none left
    have h0 := zero_cond hc.1
    have hkp : (g 41).getLsbD 0 = true := by
      have := hc.2.1
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) 1#64) 0#64) = true at this
      rwa [kp_eval] at this
    rcases hk1 hkp with ⟨hκ, h42, -, -⟩ | ⟨hκ, -, -⟩
    · exact absurd (h42.symm.trans h0) (runs_addr hpre hκ).2.1
    · obtain ⟨g', h40', hg'⟩ := gap hκ hm hpc eHs0 (by decide) (by decide) rfl rfl rfl (by decide)
      exact .done _ ⟨g', h40', .inr hg'⟩
  · -- kept, a run: read it
    have h0 := nzero_cond hc.1
    have hkp : (g 41).getLsbD 0 = true := by
      have := hc.2.1
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) 1#64) 0#64) = true at this
      rwa [kp_eval] at this
    rcases hk1 hkp with ⟨hκ, h42, h43, -⟩ | ⟨-, h42, -⟩
    · obtain ⟨tq', fa'⟩ := tqfa_keep hv (σ := σHr1) (by decide) tq fa
      have e42 : gOf σHr1 env 42 = g 42 := rfl
      refine .done _ ⟨gOf σHr1 (h.envAt k g st.data), rfl, .inl (fstep hpre hS hA (fun h => h.1) (A := h) (B := rr) (locA := 712) (locB := 712) rfl rfl
        ⟨by decide, by decide⟩ rfl rfl hm hpc eHr1 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
        (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) rr_kinds rfl (fun j b len hj hh => ?_)
        (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
        ⟨tq', fa', ⟨h32, hlt, ?_, κ, hκ, hah, h42, h43⟩, wq hm eHr1 rfl rfl⟩)⟩
      · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := rr) rfl hj hh
        rw [e42, h42]
        exact ⟨run_inK (env_runs hpre) hκ, by decide⟩
      · show (BinOp.apply .merge .W8 _ 1#64).getLsbD 0 = true
        exact kp_set _
    · exact absurd h42 h0
  · -- not kept, none left
    have h0 := zero_cond hc.1
    have hkp : (g 41).getLsbD 0 = false := by
      have := hc.2.1
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) 1#64) 0#64) = false at this
      rwa [kp_eval] at this
    have h43 := hk0 hkp
    have hκ : κ = identity.length := by
      by_contra hne
      have hκ : κ < identity.length := by have := hah.1; omega
      apply (runs_addr hpre hκ).2.1
      have e : r13S.eval env = g 43 := by
        show (if (!CmpOp.apply .eq .W64 (g 43) (g 46)) = true then g 43 else BitVec.ofNat 64 0) = g 43
        rw [eq64, h43, fa.g46, beq_false_of_ne (runs_addr hpre hκ).2.2]
        rfl
      rw [← h43, ← e]; exact h0
    obtain ⟨g', h40', hg'⟩ := gap hκ hm hpc eHs2 (by decide) (by decide) rfl rfl rfl (by decide)
    exact .done _ ⟨g', h40', .inr hg'⟩
  · -- not kept, fetch the next run and read it
    have h0 := nzero_cond hc.1
    have hkp : (g 41).getLsbD 0 = false := by
      have := hc.2.1
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) 1#64) 0#64) = false at this
      rwa [kp_eval] at this
    have h43 := hk0 hkp
    have hne : g 43 ≠ g 46 := fun e => by
      apply h0
      show (if (!CmpOp.apply .eq .W64 (g 43) (g 46)) = true then g 43 else BitVec.ofNat 64 0) = 0#64
      rw [eq64, e]; simp
    have hκ : κ < identity.length := by
      rcases Nat.lt_or_ge κ identity.length with h | h
      · exact h
      · exact absurd (by rw [h43, fa.g46, show κ = identity.length by have := hah.1; omega]) hne
    obtain ⟨tq', fa'⟩ := tqfa_keep hv (σ := σHr3) (by decide) tq fa
    have e42 : gOf σHr3 env 42 = g 43 := by
      rw [gOf_lookup (T := r13S) rfl]
      show (if (!CmpOp.apply .eq .W64 (g 43) (g 46)) = true then g 43 else BitVec.ofNat 64 0) = g 43
      rw [eq64]; simp [hne]
    have e43 : gOf σHr3 env 43 = runsP m0 + BitVec.ofNat 64 (16 * (κ + 1)) := by
      rw [gOf_lookup (T := adv43) rfl]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
        (if (!CmpOp.apply .eq .W64 (g 43) (g 46)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BitVec.ofNat 64 4)) (g 43) = _
      rw [eq64, beq_false_of_ne hne, Bool.not_false]
      simp only [ite_true]
      rw [show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 4) = 16#64 from adv_one, add64, h43, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm,
        BitVec.add_assoc]
    refine .done _ ⟨gOf σHr3 (h.envAt k g st.data), rfl, .inl (fstep hpre hS hA (fun h => h.1) (A := h) (B := rr) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc eHr3 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) rr_kinds rfl (fun j b len hj hh => ?_)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
      ⟨tq', fa', ⟨h32, hlt, ?_, κ, hκ, hah, by rw [e42, h43], e43⟩, wq hm eHr3 rfl rfl⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := rr) rfl hj hh
      rw [e42, h43]
      exact ⟨run_inK (env_runs hpre) hκ, by decide⟩
    · show (BinOp.apply .merge .W8 _ 1#64).getLsbD 0 = true
      exact kp_set _

omit [Host] in
/-- The segment's end: the smaller of the rows' end and `x`. -/
theorem minS_toNat [Kraken.Labels] {env : Env} {x : Sym} :
    ((minS x).eval env).toNat = min (env.vars 33).toNat (x.eval env).toNat := by
  show (if CmpOp.apply .ult .W64 (env.vars 33) (x.eval env) = true then env.vars 33 else x.eval env).toNat = _
  exact ite_ult_toNat _ _

/-- **From the run read**: the segment it holds from the row, or the gap to its start. -/
theorem rr_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) rr
      (FoldP pairs rows identity values r identityPairs eq dst index S m0
        (fun g d => RQ identity index m0 g ∧ WQ values r identity index g d)) g st) :
    Eventually C.tr (fun st' => ∃ g', g' 40 = g 40 ∧
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) sg
        (FoldP pairs rows identity values r identityPairs eq dst index S m0
          (fun g d => GQ identity index m0 g ∧ WQ values r identity index g d)) g' st') st := by
  obtain ⟨hB, tq, fa, ⟨h32, hlt, h48, κ, hκ, hah, h42, h43⟩, hst⟩ := hA.p
  have hf := hA.fixed
  let env := rr.envAt k g st.data
  have hv : env.vars = g := rfl
  have hs := hpre.2.2.2.2.1
  obtain ⟨-, -, -, -, -, hr, -, -⟩ := env_parts hpre
  have hb : env.base 17 = runsP m0 + BitVec.ofNat 64 (16 * κ) := by
    have : (rr.regions g)[17]? = some (g 42, 16) := by rw [Cut.regions_get]; rfl
    rw [Env.base_eq (env := env) this, h42]
  have eS := start_load hpre (by omega) hB (env := env) rfl hκ hb
  have eE := end_load hpre (by omega) hB (env := env) rfl (env_runs hpre) hκ hb
  have hS64 := (hr.2 κ hκ).1.1
  have hE64 := (hr.2 κ hκ).2.1
  have hend := hah.2.2 hκ
  have hlo := FoldWindow.sorted_lt hs hκ
  have wq : ∀ {σ : List (Nat × Sym)} {Sy : SState} {st' : MachineState},
      Match env Sy st'.data → edgeOk2 σ rr sg 17 Sy limF = true → σ.lookup 22 = none → σ.lookup 40 = none →
      WQ values r identity index (gOf σ env) st'.data := fun {σ Sy st'} hm hok h22 h40 => by
    have := wq_keep (k := k) hpre hS (A := rr) rfl hA.wf hf hB.g22 hm hok h22 hst
    rw [WQ, gOf_keep h40]; exact this
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := cuts) (jt := jumpTargets) wRr ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the run holds the row: its rows to its end, or the rows' end
    have hin : identity[κ].1 ≤ (g 40).toNat := by
      have := hc.1
      change (CmpOp.apply .ult .W64 (env.load 17 0 8) (g 40) || CmpOp.apply .eq .W64 (env.load 17 0 8) (g 40)) = true
        at this
      rw [eS, ult64, eq64, Bool.or_eq_true] at this
      rcases this with h | h
      · simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at h; omega
      · rw [← beq_iff_eq.mp h]; simp [Nat.mod_eq_of_lt hS64]
    obtain ⟨tq', fa'⟩ := tqfa_keep hv (σ := σRs0) (by decide) tq fa
    have e51 : (gOf σRs0 env 51).toNat = min (g 33).toNat identity[κ].2 := by
      rw [gOf_lookup (T := minS (.load 17 8 8)) rfl, minS_toNat]
      show min (g 33).toNat (env.load 17 8 8).toNat = _
      rw [eE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hE64]
    have e40 : gOf σRs0 env 40 = g 40 := rfl
    refine .done _ ⟨gOf σRs0 (rr.envAt k g st.data), rfl, fstep hpre hS hA (fun h => h.1) (A := rr) (B := sg) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc eRs0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712) sg_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := sg) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
      ⟨tq', fa', ⟨by rw [e40]; exact h32, by rw [e40, e51]; exact Nat.lt_min.mpr ⟨hlt, hend⟩,
        by rw [e51]; exact Nat.min_le_left _ _, fun row h1 h2 => ?_, fun h => ?_⟩, wq hm eRs0 rfl rfl⟩⟩
    · rw [gOf_lookup (T := .bin .merge .W8 (.reg .rdx) (.lit 1)) rfl]
      show _ ↔ idf (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1)) = true
      rw [idf_set]
      rw [e40] at h1
      rw [e51] at h2
      exact iff_of_true (FoldWindow.next_in hκ hin h1 (by omega)) rfl
    · rw [e51, show gOf σRs0 env 33 = g 33 from rfl] at h
      rw [e51]
      have he : min (g 33).toNat identity[κ].2 = identity[κ].2 := by omega
      rw [he]
      refine ⟨κ + 1, ahead_in hs hah hκ, fun _ => by rw [gOf_keep (by decide)]; exact h43, fun h => absurd h ?_⟩
      show ¬(BitVec.ofNat 64 0).getLsbD 0 = true
      decide
  · -- the run starts after the row: the gap to its start, or to the rows' end
    have hgt : (g 40).toNat < identity[κ].1 := by
      have := hc.1
      change (CmpOp.apply .ult .W64 (env.load 17 0 8) (g 40) || CmpOp.apply .eq .W64 (env.load 17 0 8) (g 40)) = false
        at this
      rw [eS, ult64, eq64, Bool.or_eq_false_iff] at this
      obtain ⟨h1, h2⟩ := this
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at h1
      have : identity[κ].1 ≠ (g 40).toNat := fun e => by
        rw [show BitVec.ofNat 64 identity[κ].1 = g 40 by rw [e]; simp] at h2; simp at h2
      omega
    obtain ⟨tq', fa'⟩ := tqfa_keep hv (σ := σRs1) (by decide) tq fa
    have e51 : (gOf σRs1 env 51).toNat = min (g 33).toNat identity[κ].1 := by
      rw [gOf_lookup (T := minS (.load 17 0 8)) rfl, minS_toNat]
      show min (g 33).toNat (env.load 17 0 8).toNat = _
      rw [eS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64]
    have e40 : gOf σRs1 env 40 = g 40 := rfl
    have e42 : gOf σRs1 env 42 = g 42 := by
      rw [gOf_lookup (T := .ptr 17 0) rfl]
      show env.base 17 + BitVec.ofInt 64 0 = g 42
      rw [hb, h42, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine .done _ ⟨gOf σRs1 (rr.envAt k g st.data), rfl, fstep hpre hS hA (fun h => h.1) (A := rr) (B := sg) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc eRs1 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712) sg_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := sg) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
      ⟨tq', fa', ⟨by rw [e40]; exact h32, by rw [e40, e51]; exact Nat.lt_min.mpr ⟨hlt, hgt⟩,
        by rw [e51]; exact Nat.min_le_left _ _, fun row h1 h2 => ?_, fun h => ?_⟩, wq hm eRs1 rfl rfl⟩⟩
    · have e41 : gOf σRs1 env 41 = 0#64 := rfl
      rw [e41, idf_zero]
      rw [e40] at h1
      rw [e51] at h2
      exact iff_of_false (FoldWindow.next_gap hs hah hκ h1 (by omega)) (by decide)
    · rw [e51, show gOf σRs1 env 33 = g 33 from rfl] at h
      rw [e51]
      have he : min (g 33).toNat identity[κ].1 = identity[κ].1 := by omega
      rw [he]
      have e48 : gOf σRs1 env 48 = g 48 := rfl
      refine ⟨κ, ahead_gap hs hah hκ (by omega) le_rfl, fun h' => absurd (h'.symm.trans (e48 ▸ h48)) Bool.false_ne_true, fun _ =>
        .inl ⟨hκ, by rw [e42, h42], by rw [gOf_keep (by decide)]; exact h43, le_rfl⟩⟩

/-- **A segment done**: the head at its end, or past the rows' end the message part. -/
theorem nx_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) nx
      (FoldP pairs rows identity values r identityPairs eq dst index S m0
        (fun g d => NQ identity index m0 g ∧ WQ values r identity index g d)) g st) :
    Eventually C.tr (fun st' => ∃ g', g' 40 = g 40 ∧ (
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ MQ values r identity index g d) g' st' ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) h
        (FoldP pairs rows identity values r identityPairs eq dst index S m0 (HQ values r identity index m0)) g' st')) st := by
  obtain ⟨hB, tq, fa, ⟨h32, hle, runs⟩, hst⟩ := hA.p
  have hf := hA.fixed
  let env := nx.envAt k g st.data
  have hv : env.vars = g := rfl
  have wq := fun {Sy : SState} {st' : MachineState} {B : Cut2} (hm : Match env Sy st'.data)
      (hok : edgeOk2 [] nx B 17 Sy limF = true) =>
    wq_keep (k := k) hpre hS (A := nx) rfl hA.wf hf hB.g22 hm hok rfl hst
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := cuts) (jt := jumpTargets) wNx ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hge : (g 33).toNat ≤ (g 40).toNat := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (g 40) (g 33)) = true at this
      rw [ult64] at this; simpa using this
    have e : (g 40).toNat = (g 33).toNat := by omega
    refine .done _ ⟨gOf [] (nx.envAt k g st.data), rfl, .inl (fstep hpre hS hA (fun h => h.1) (A := nx) (B := ms) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc eNm (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712) ms_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := ms) rfl hj hh) id) (fun hB' => task_alias rfl hB' tq.2.2)
      (fun q hq => by cases hq) ⟨tq, ?_⟩)⟩
    have := wq hm eNm
    rw [MQ, show gOf [] env 33 = g 33 from rfl, ← e]
    exact this
  · have hlt' : (g 40).toNat < (g 33).toNat := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (g 40) (g 33)) = false at this
      rw [ult64] at this; simpa using this
    refine .done _ ⟨gOf [] (nx.envAt k g st.data), rfl, .inr (fstep hpre hS hA (fun h => h.1) (A := nx) (B := h) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc eNh (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712) h_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := h) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq.2.2 fa.g63 fa.g64) (fun q hq => by cases hq)
      ⟨tq, fa, h32, hlt', runs hlt', wq hm eNh⟩)⟩

end

end ProverAsm.Bus.X64.Fams
