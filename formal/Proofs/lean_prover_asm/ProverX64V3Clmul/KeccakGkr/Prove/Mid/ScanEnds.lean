module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKit
public import ProverX64V3Clmul.KeccakGkr.Prove.SwCall
public import ProverX64V3Clmul.Runtime.StopIn
public import ProverAsm.Runtime.X64.Reach
public import ProverAsm.Runtime.X64.CommitStage
public import ProverAsm.Runtime.X64.GrowOneKg

/-!
# Where the slot scans stop

The scans of the weighted slots and their groups (267 to 702 in `Witness::prove`) call `malloc` (317, 489), `realloc` (398, 564) and
`RawVec::grow_one`. `scanStage` lists them. The code's other stops on the way are not reached: the slot numbers are below the weights' length
(`head_eval`, `phase_eval`), and a `Vec` of slots that is full holds at most as many as there are slots, so its next capacity is in bounds.

`ScanEnds k s0 E Stp`: each of these failures, in a run from `s0`, is one of the stops `Stp`. `E` is what `grow_one` stops at.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr (slotsUpto_length_le)

@[expose] public section

section
variable [Host] {k : Nat} {s0 : MachineState} {E Stp : MachineState → Prop}

/-- **The calls of the slot scans that may fail** in `Witness::prove`, placed at `k`: `malloc` and `realloc` of each table's `Vec`, each before
`raw_vec::handle_error`, and the groups' `grow_one`, whose own failed allocation the stage does not name (`AllocStop`). -/
def scanStage (k : Nat) : Stage where
  libs := [.c "malloc" (Host.addrOf (k + 317)) VecExit, .c "malloc" (Host.addrOf (k + 489)) VecExit,
    .c "realloc" (Host.addrOf (k + 398)) VecExit, .c "realloc" (Host.addrOf (k + 564)) VecExit]
  subs := [SubSite.place ProverAsm.Runtime.X64.GrowOneKg.growOneSym AllocStop]

/-- **The run from `s` is in a call of `grow_one`, at a stop `E`.** -/
def GrowEnd (E : MachineState → Prop) (s st : MachineState) : Prop :=
  ∃ c, Reaches s c ∧ c.pc = Kraken.label! ProverAsm.Runtime.X64.GrowOneKg.growOneSym ∧ Reaches c st ∧ E st

theorem GrowEnd.pre {s st : MachineState} (h0 : Reaches s0 s) (h : GrowEnd E s st) : GrowEnd E s0 st :=
  let ⟨c, h1, h2⟩ := h
  ⟨c, h0.trans h1, h2⟩

/-- **The scans' failures are among the stops `Stp`.** -/
structure ScanEnds (k : Nat) (s0 : MachineState) (E Stp : MachineState → Prop) : Prop where
  malloc : ∀ {r st : MachineState}, r.pc = Host.addrOf (k + 317) ∨ r.pc = Host.addrOf (k + 489) → CallAnswered "malloc" s0 r 0 → Reaches r st →
    FailStop st → Stp st
  realloc : ∀ {r st : MachineState}, r.pc = Host.addrOf (k + 398) ∨ r.pc = Host.addrOf (k + 564) → CallAnswered "realloc" s0 r 0 → Reaches r st →
    FailStop st → Stp st
  grow : ∀ {st : MachineState}, GrowEnd E s0 st → Stp st

theorem ScanEnds.any : ScanEnds k s0 AtStop AtStop := ⟨fun _ _ _ h ↦ h.atStop, fun _ _ _ h ↦ h.atStop, fun ⟨_, _, _, _, h⟩ ↦ h⟩

/-- **The scans' named stops.** -/
theorem ScanEnds.stage : ScanEnds k s0 AllocStop (StageStop (scanStage k) s0) where
  malloc h ha hr hs := h.elim (fun h ↦ .lib (c := .c "malloc" (Host.addrOf (k + 317)) VecExit) (by simp [scanStage]) hs (h ▸ ha.answered hr))
    fun h ↦ .lib (c := .c "malloc" (Host.addrOf (k + 489)) VecExit) (by simp [scanStage]) hs (h ▸ ha.answered hr)
  realloc h ha hr hs := h.elim (fun h ↦ .lib (c := .c "realloc" (Host.addrOf (k + 398)) VecExit) (by simp [scanStage]) hs (h ▸ ha.answered hr))
    fun h ↦ .lib (c := .c "realloc" (Host.addrOf (k + 564)) VecExit) (by simp [scanStage]) hs (h ▸ ha.answered hr)
  grow := fun ⟨_, h1, h2, h3, h4⟩ ↦ .sub (d := SubSite.place _ AllocStop) List.mem_cons_self h1 h2 ⟨h3, h4⟩

/-- **`grow_one` of the groups from its placed code and the allocator's contracts**: it returns, or stops at a failed allocation. -/
theorem growOne_named {kg kf : Nat} (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne5.code kg)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 96 ≤ S) : ProverX64V3Clmul.Runtime.GrowOneStopFor AllocStop ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 rt S := fun _ _ _ hm hf ↦
  (ProverAsm.Runtime.X64.GrowOneKg.grow_one_run hp (ProverAsm.Runtime.X64.FinishGrowKg.fg_spec hpf hmal hre (S := Sr + 48) (Nat.le_refl _)) (by omega) hm).mono
    fun _ h ↦ h.imp_right fun h ↦ (h.2 hf).alloc

/-- **`At2.walk` with the run from its start**: each leaf's continuation is given that `st` reaches the leaf's state. -/
theorem walkReach {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel)
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_thenReach hp hw hA.wf hret hA.pc hA.m cont

/-- **A call of `l` that returned with RAX `v`**, from the run to its return. -/
theorem answered_of {l : Label} {s c r : MachineState} {v : BitVec 64} {i : Nat} (h0 : Reaches s c) (hpc : c.pc = Kraken.label! l)
    (hret : retOf c.data = Host.addrOf (k + i)) (hr : Reaches c r) (hr1 : r.pc = Host.addrOf (k + i))
    (hsp : rspOf r.data = rspOf c.data + 8#64) (hv : reg r.data .rax = v) : CallAnswered l s r v :=
  ⟨c, h0, hpc, hret.trans hr1.symm, hr, hsp, hv⟩

end

section
variable [Kraken.Labels] {c : Call} {ex : List ProverAsm.Statement.TranscriptTier.Region} {g : Nat → BitVec 64} {d : MachineData} {env : Env}

/-- **Phase `a`'s bounds check passes**: slot `s` is not `(len + 64) / 64`. -/
theorem head_eval (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t) (hv : env.vars = g) :
    (SBool.cmp .eq .W64 (.var 64) (.bin .shr .W64 (.bin .add .W64 (.var (lenV t)) (.lit 64)) (.lit 6))).eval env = false := by
  obtain ⟨hlen, hlt⟩ := hsk.len ht
  have h64 : (Sym.var 64).eval env = BitVec.ofNat 64 (sOf g) := by
    show env.vars 64 = _
    rw [hv]; exact (toNat_ofNat_eq (g 64)).symm
  have hn : sOf g < (wM c t).size / 64 := hs
  rw [eq_cond h64 (shr6_eval (add_eval 64 (x := .var (lenV t)) (by show env.vars _ = _; rw [hv]; exact hlen)) (by omega)) (by omega) (by omega)]
  exact decide_eq_false (by omega)

/-- The slot's first weight, `64 s`. -/
theorem shl6_eval {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a) :
    (Sym.bin .shl .W64 x (.lit 6)).eval env = BitVec.ofNat 64 (64 * a) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, h6]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a) <<< 6).toNat = 64 * a % 2 ^ 64
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Phase `b`'s bounds checks pass**: the slot's `64` weights are in the table. -/
theorem phase_eval (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t) (hv : env.vars = g) :
    (SBool.cmp .ult .W64 (.var (lenV t)) (.bin .shl .W64 (.var 64) (.lit 6))).eval env = false ∧
    ∀ n ≤ 64, (SBool.cmp .ult .W64 (.bin .sub .W64 (.var (lenV t)) (.bin .shl .W64 (.var 64) (.lit 6))) (.lit n)).eval env = false ∧
      (n < 64 → (SBool.cmp .eq .W64 (.bin .sub .W64 (.var (lenV t)) (.bin .shl .W64 (.var 64) (.lit 6))) (.lit n)).eval env = false) := by
  obtain ⟨hlen, hlt⟩ := hsk.len ht
  have h64 : (Sym.var 64).eval env = BitVec.ofNat 64 (sOf g) := by
    show env.vars 64 = _
    rw [hv]; exact (toNat_ofNat_eq (g 64)).symm
  have hn : sOf g < (wM c t).size / 64 := hs
  have hl : (Sym.var (lenV t)).eval env = BitVec.ofNat 64 (wM c t).size := by show env.vars _ = _; rw [hv]; exact hlen
  have hsh := shl6_eval h64
  have hd : (Sym.bin .sub .W64 (.var (lenV t)) (.bin .shl .W64 (.var 64) (.lit 6))).eval env = BitVec.ofNat 64 ((wM c t).size - 64 * sOf g) := by
    show BinOp.apply .sub .W64 ((Sym.var (lenV t)).eval env) ((Sym.bin .shl .W64 (.var 64) (.lit 6)).eval env) = _
    rw [hl, hsh]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  refine ⟨?_, fun n hn64 ↦ ⟨?_, fun hn63 ↦ ?_⟩⟩
  · rw [ult_cond hl hsh (by omega) (by omega)]; exact decide_eq_false (by omega)
  · rw [ult_cond hd (lit_eval n) (by omega) (by omega)]; exact decide_eq_false (by omega)
  · rw [eq_cond hd (lit_eval n) (by omega) (by omega)]; exact decide_eq_false (by omega)

/-- **The next capacity of a full `Vec` of slots is in bounds**: it is twice the number of slots kept, and there are less than `2 ^ 57`. -/
theorem full_cap (hsk : ScanK c ex g d) {t : Nat} (ht : t < 2) (hs : sOf g < nSlots c t) {n cp : Nat} (hv : env.vars = g)
    (hcnt : g n = BitVec.ofNat 64 (ProverAsm.Model.KeccakGkr.slotsUpto (wM c t) (sOf g)).length) (hcap : 4 ≤ (g cp).toNat)
    (hfull : (SBool.cmp .eq .W64 (.var n) (.var cp)).eval env = true) :
    (SBool.and (.not (.cmp .ult .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var cp) (.var cp)) (.lit 0)) (.lit 1)
        (.bin .add .W64 (.var cp) (.var cp))) (.lit 1152921504606846975)))
      (.not (.cmp .eq .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var cp) (.var cp)) (.lit 0)) (.lit 1)
        (.bin .add .W64 (.var cp) (.var cp))) (.lit 1152921504606846975)))).eval env = false := by
  obtain ⟨-, hlt⟩ := hsk.len ht
  have hn : sOf g < (wM c t).size / 64 := hs
  have hle := slotsUpto_length_le (wM c t) (sOf g)
  have he : g n = g cp := by
    have : env.vars n = env.vars cp := by simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval] using hfull
    rwa [hv] at this
  have hc : (g cp).toNat < 2 ^ 57 := by
    rw [← he, hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hcv : (Sym.var cp).eval env = BitVec.ofNat 64 (g cp).toNat := by show env.vars cp = _; rw [hv]; exact (toNat_ofNat_eq _).symm
  have hd : (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var cp) (.var cp)) (.lit 0)) (.lit 1) (.bin .add .W64 (.var cp) (.var cp))).eval env =
      BitVec.ofNat 64 (2 * (g cp).toNat) := by
    have h0 := zero_cond hcv (g cp).isLt
    rw [decide_eq_false (show ¬ (g cp).toNat = 0 by omega)] at h0
    show (if (SBool.cmp .eq .W64 (.bin .and .W64 (.var cp) (.var cp)) (.lit 0)).eval env = true then _ else
      BinOp.apply .add .W64 ((Sym.var cp).eval env) ((Sym.var cp).eval env)) = _
    rw [h0, hcv]
    simp only [Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    congr 1; omega
  have hu := ult_cond hd (lit_eval 1152921504606846975) (by omega) (by norm_num)
  rw [decide_eq_true (by omega)] at hu
  show (!(SBool.cmp .ult .W64 _ _).eval env && !(SBool.cmp .eq .W64 _ _).eval env) = false
  rw [hu]; rfl

/-- **The groups are few**: at most one for each weighted slot of the two tables, whose slots are at most `2 ^ 10`. -/
theorem groups_le (he : Entry c) {t j : Nat} {gs : List (Nat × List Nat)} (h : GrpDone c t j gs g d) : gs.length ≤ 2048 := by
  have hp : 2 ^ (shM c).slotLog ≤ 1024 := Nat.pow_le_pow_right (by decide) (slotLog_shM he)
  have h0 : (slotsM c 0).length ≤ 1024 := by
    have h1 := slotsUpto_length_le (wM c 0) (nSlots c 0)
    have h2 : (wM c 0).size = 64 * 2 ^ (shM c).slotLog := ProverAsm.Model.KeccakGkr.size_slotWeights _ _ _ _
    rw [slotsM_eq]
    unfold nSlots at h1 ⊢
    omega
  have h1 : (slotsM c 1).length ≤ 1024 := by
    have h1 := slotsUpto_length_le (wM c 1) (nSlots c 1)
    have h2 : (wM c 1).size = 64 * 2 ^ (shM c).slotLog := he.bws
    rw [slotsM_eq]
    unfold nSlots at h1 ⊢
    omega
  have e : groupsM c = tblGroups c 0 ++ tblGroups c 1 := by
    simp [groupsM, ProverAsm.Model.KeccakGkr.stepGroups, tblGroups, grps, slotsM, wtsM, List.range_succ]
  have hl : (groupsM c).length ≤ (slotsM c 0).length + (slotsM c 1).length := by
    rw [e, List.length_append]
    simp only [tblGroups, grps, List.length_map]
    exact Nat.add_le_add (ProverAsm.Model.KeccakGkr.splitGroups_length_le _ _) (ProverAsm.Model.KeccakGkr.splitGroups_length_le _ _)
  have hg : gs.length ≤ (groupsM c).length := by
    rw [h.split, List.length_append, List.length_append]; omega
  omega

/-- **The code's `j & j = 0` taken.** -/
theorem zero_of {j : Nat} (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = true) : env.vars j = 0 := by
  rw [zero_cond (x := .var j) (a := (env.vars j).toNat) (toNat_ofNat_eq _).symm (env.vars j).isLt] at h
  exact BitVec.eq_of_toNat_eq (by simpa using of_decide_eq_true h)

end

end

end ProverX64V3Clmul.KeccakGkr.Prove
