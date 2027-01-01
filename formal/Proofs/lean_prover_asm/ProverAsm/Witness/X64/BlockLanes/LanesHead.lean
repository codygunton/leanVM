module

public import ProverAsm.Witness.X64.BlockLanes.LanesCall
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `block_lanes_into`'s `lanes` closure: its prologue and its lane loop's head

- `prologue_spec`: from the entry, the pushes, the frame, `25·mm` at frame offset `24` and the frame
  pointers (the walk `wP`, from `pT`) reach the lane loop's head with `Call.LaneInv c 0`;
- `laneHead_spec`: from the lane loop's head for lane `l`, the walk `wLH` reaches the word loop's
  head for lane `l`'s word `0` (`Call.WordInv c l 0`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1 ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Tpl M32 sub_add_ofNat align_bound mm25S)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The frame and the pushes with the return address. -/
def pRegions (c : Call) : List (BitVec 64 × Nat) := [(c.F, 672), (c.rsp0 - 48#64, 56)]

/-- The prologue's ghosts: the arguments RDI, RSI, RDX and RCX. -/
def pVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 80 then m.regs.get64 .rdi else if j = 81 then m.regs.get64 .rsi
  else if j = 82 then m.regs.get64 .rdx else m.regs.get64 .rcx

/-- The prologue's environment at the entry. -/
def pEnv (c : Call) : Env := pT.env c.m0 (pRegions c) (pVars c.m0)

/-- The lane loop's head's environment at `d`, for lane `l`. -/
def lEnv (c : Call) (l : Nat) (d : MachineData) : Env :=
  lT.env d [(c.F, 672)] fun _ ↦ BitVec.ofNat 64 l

end

end

public section

/-- A frame pointer's value, from the frame's. -/
theorem ptr_eval [Kraken.Labels] {env : Env} {x : Sym} {F : BitVec 64} (hx : x.eval env = F) (o : Nat) :
    (Sym.bin .add .W64 x (.lit o)).eval env = Transpose.symVal F (.ptr 0 (o : Int)) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Transpose.symVal, hx, BitVec.ofInt_natCast]

/-- A shift left by `6`. -/
theorem shl6 [Kraken.Labels] {env : Env} {x : Sym} :
    (Sym.bin .shl .W64 x (.lit 6)).eval env = x.eval env <<< 6 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

/-- A shift left by `9`. -/
theorem shl9 [Kraken.Labels] {env : Env} {x : Sym} :
    (Sym.bin .shl .W64 x (.lit 9)).eval env = x.eval env <<< 9 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

/-- `ofNat`s below `2 ^ 64` are equal as their values. -/
theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ hab (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [this, hab]

/-- A comparison of a register holding `a` with the literal `b`. -/
theorem cmp_eval [Kraken.Labels] {env : Env} {r : Reg64} {a b : Nat} (hr : env.regs r = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.reg r) (.lit b)).eval env = decide (a = b) := by
  show (low .W64 (env.regs r) == low .W64 (BitVec.ofNat 64 b)) = _
  rw [low_W64, low_W64, hr, ofNat_beq ha hb]

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

theorem toNat_push : (c.rsp0 - 48#64).toNat = c.rsp0.toNat - 48 := h.toNat_rsp0_sub (o := 48) (by decide)

/-- **The prologue's environment is well formed.** -/
theorem pRegions_wf {t : Tpl} {d : MachineData} (hk : Kept c.m0.dmem d.dmem) {vars : Nat → BitVec 64} :
    (t.env d (pRegions c) vars).WFRo := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  have hP := h.toNat_push
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' _ hne hb hb' ↦ ?_)
  · simp only [pRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ hk _ (h.mapped_stack (a := c.F) (k := 672) hS (by omega) i hi),
        show c.F.toNat + 672 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ hk _ (h.mapped_stack (a := c.rsp0 - 48#64) (k := 56) (by omega) (by omega) i hi),
        show (c.rsp0 - 48#64).toNat + 56 ≤ 2 ^ 64 by omega⟩
  · rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;>
      simp only [pRegions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb hb' <;>
      obtain ⟨rfl, rfl⟩ := hb <;> obtain ⟨rfl, rfl⟩ := hb'
    · exact absurd rfl hne
    · unfold Apart; omega
    · unfold Apart; omega
    · exact absurd rfl hne

omit h in
theorem subS_eval : subS.eval (pEnv c) = c.F := by
  simp only [subS, andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((c.rsp0 - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 672 = _
  rw [BitVec.ofInt_ofNat, BitVec.add_zero]
  rfl

/-- **The template describes the entry.** -/
theorem pEnv_match : Match (pEnv c) pT.S c.m0 := by
  have hF := h.F_facts
  have hX : (c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32 = c.F + 672#64 := by
    show _ = ((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 672#64 + 672#64
    rw [BitVec.sub_add_cancel]
  refine Tpl.match_of (by simp [RegionsOk, pRegions, pT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [pT] at hp)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun wr hw ↦ by simp [pT] at hw) (fun p hp ↦ by simp [pT] at hp)
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show c.rsp0 = (c.rsp0 - 48#64) + BitVec.ofInt 64 48
      rw [BitVec.ofInt_ofNat, BitVec.sub_add_cancel]
    all_goals rfl
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show c.F.toNat % 16 = 0
      omega
    · exact align_bound (r := 0) (k := 5) (by decide) hF.1
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show andS.eval (pEnv c) = c.F + BitVec.ofInt 64 672
      simp only [andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show (c.rsp0 - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32 = _
      rw [BitVec.ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.add_zero, hX]
    · show subS.eval (pEnv c) = c.F + BitVec.ofInt 64 0
      rw [subS_eval, BitVec.ofInt_ofNat, BitVec.add_zero]

omit h in
/-- A word the prologue pushes. -/
theorem prologue_push {d : MachineData} (hm : Match (pEnv c) wP.S0 d) {o a : Nat} {r : Reg64}
    (ho : o + a = 48) (ha : 8 ≤ a) (hw : ∀ i < 8, findWrite 1 (o + i) wP.S0.mem = some (.reg r, i)) :
    WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat := by
  have := wordAt_of_byteOf (hm.bytesAt_write (r := 1) (b := c.rsp0 - 48#64) (sz := 56) rfl
    (by omega) hw)
  rwa [sub_add_ofNat (by omega) (by decide), show 48 - o = a by omega] at this

/-- RDX at the entry, `mm`. -/
theorem rdx_eq : c.m0.regs.get64 .rdx = BitVec.ofNat 64 c.mm := by
  apply BitVec.eq_of_toNat_eq
  rw [h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← h.rdx]; exact BitVec.isLt _)]

/-- RSI at the entry, the slice's length. -/
theorem rsi_eq : c.m0.regs.get64 .rsi = BitVec.ofNat 64 c.len := by
  apply BitVec.eq_of_toNat_eq
  rw [h.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.len_lt]

/-- `25·mm`, as the prologue computes it. -/
theorem mm25_eval : mm25S.eval (pEnv c) = BitVec.ofNat 64 (25 * c.mm) := by
  simp only [mm25S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (pEnv c).vars 82 = c.m0.regs.get64 .rdx from rfl, h.rdx_eq]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  ring

/-- **The prologue's leaf**: the lane loop's head for lane `0`. -/
theorem prologue_leaf {d : MachineData} (hm : Match (pEnv c) wP.S0 d) : c.LaneInv 0 d := by
  have hwf : (pEnv c).WFRo := h.pRegions_wf (t := pT) (Kept.refl _)
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  have hP := h.toNat_push
  obtain ⟨hrsp, hrbp, hr10, hr11, hrbx, hr14, hr15, hrdi, hrsi, hrcx, hlim⟩ := wP_leaf
  obtain ⟨p0, p8, p16, p24, p32, p40, f24⟩ := wP_writes
  have hf24 := wordAt_of_byteOf (hm.bytesAt_write (r := 0) (b := c.F) (sz := 672) rfl (by decide) f24)
  rw [h.mm25_eval] at hf24
  refine ⟨⟨?_, ?_, prologue_push hm rfl (by decide) p0, prologue_push hm rfl (by decide) p8,
    prologue_push hm rfl (by decide) p16, prologue_push hm rfl (by decide) p24,
    prologue_push hm rfl (by decide) p32, prologue_push hm rfl (by decide) p40, hf24,
    fun p hp ↦ ?_, (hm.regs _ _ hrdi).trans h.rdi, (hm.regs _ _ hrsi).trans h.rsi_eq,
    (hm.regs _ _ hrcx).trans h.rcx, ?_, hm.kept_ro hwf, hm.df.trans h.df⟩, by decide,
    by rw [hm.regs _ _ hr15]; rfl, fun l' hl' ↦ absurd hl' (Nat.not_lt_zero _)⟩
  · rw [rspOf, hm.regs _ _ hrsp, subS_eval]
  · rw [hm.regs _ _ hrbp]
    show c.rsp0 - 48#64 + BitVec.ofInt 64 40 = _
    rw [BitVec.ofInt_ofNat]
    exact sub_add_ofNat (by decide) (by decide)
  · simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hm.regs _ _ hr10]; exact ptr_eval subS_eval 384
    · rw [hm.regs _ _ hr11]; exact ptr_eval subS_eval 256
    · rw [hm.regs _ _ hrbx]; exact ptr_eval subS_eval 192
    · rw [hm.regs _ _ hr14]; exact ptr_eval subS_eval 160
  · refine (hm.sameOutside_within hwf hlim).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [pEnv, Tpl.env, Env.ofMachine, pRegions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h.changes_of (by simp only at h1; omega) (by simp only at h2; omega)
    · simp only [pEnv, Tpl.env, Env.ofMachine, pRegions, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h.changes_of (by simp only at h1; omega) (by simp only at h2; omega)

/-- The frame's region, from a loop head. -/
theorem frame_wf {t : Tpl} {d : MachineData} (hb : c.Base d) {vars : Nat → BitVec 64} :
    (t.env d [(c.F, 672)] vars).WFRo := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' _ hne hb1 hb2 ↦ ?_)
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨fun i hi ↦ hb.kept _ (h.mapped_stack (a := c.F) (k := 672) hS (by omega) i hi),
      show c.F.toNat + 672 ≤ 2 ^ 64 by omega⟩
  · have h1 := (List.getElem?_eq_some_iff.mp hb1).1
    have h2 := (List.getElem?_eq_some_iff.mp hb2).1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega

/-- The lane's offsets fit in 64 bits. -/
theorem lane_lt {l : Nat} (hl : l < 25) : (25 * c.mm + l) * 512 + 512 ≤ c.len ∧ c.len < 2 ^ 64 := by
  have h1 := h.len
  have h2 : (25 * c.mm + l) * 512 + 512 ≤ 512 * (25 * (c.mm + 1)) :=
    calc (25 * c.mm + l) * 512 + 512 = 512 * (25 * c.mm + l + 1) := by ring
      _ ≤ 512 * (25 * (c.mm + 1)) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨Nat.le_trans h2 h1, h.len_lt⟩

end Call.Ok

section
variable [Host] {c : Call} {k : Nat}

/-- **The prologue**: from the closure's entry, the machine reaches the lane loop's head for lane
`0`. -/
theorem prologue_spec (hp : Placed code k) (h : c.Ok) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + laneAt) ∧ c.LaneInv 0 st.data)
      ⟨c.m0, Host.addrOf (k + 0)⟩ :=
  walk_then (env := pEnv c) (st := ⟨c.m0, _⟩) hp wP (h.pRegions_wf (Kept.refl _)) ⟨trivial, trivial⟩ rfl
    h.pEnv_match ⟨fun _ hl ↦ .done _ ⟨hl.2.2, h.prologue_leaf hl.1⟩, trivial⟩

/-- **The lane loop's head**: from it for lane `l`, the machine reaches the word loop's head for
lane `l`'s word `0`. -/
theorem laneHead_spec (hp : Placed code k) (h : c.Ok) {l : Nat} {d : MachineData} (hi : c.LaneInv l d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + wordAt) ∧ c.WordInv l 0 st.data)
      ⟨d, Host.addrOf (k + laneAt)⟩ := by
  have hb := hi.base
  have hwf : (lEnv c l d).WFRo := h.frame_wf hb
  have hmatch : Match (lEnv c l d) lT.S d := by
    refine Tpl.match_of (by simp [RegionsOk, lT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [lT] at hp)
      (fun p hp ↦ by simp [lT] at hp) (fun p hp ↦ by simp [lT] at hp) (fun wr hw ↦ by simp [lT] at hw)
      (fun p hp ↦ by simp [lT] at hp)
    simp only [lT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf d = c.F + BitVec.ofInt 64 0
      rw [hb.rsp]; simp
    · exact hi.r15
  obtain ⟨hrax, hrsp, hr12, hr13, hr15, hmem, hkeep⟩ := wLH_leaf
  obtain ⟨hlen, hlt⟩ := h.lane_lt hi.hl
  refine walk_then hp wLH hwf ⟨trivial, trivial⟩ rfl hmatch ⟨fun st hst ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hst
  refine .done _ ⟨hpc, ?_⟩
  have heq : ∀ a, st.data.dmem.get? a = d.dmem.get? a := fun a ↦
    hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) a (by simp)
  have hk : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r10, .r11, .r14],
      st.data.regs.get64 r = d.regs.get64 r := fun r hr ↦ hm.regs _ _ (Transpose.keeps_get hkeep hr)
  have h24 : (lEnv c l d).load 0 24 8 = BitVec.ofNat 64 (25 * c.mm) := by
    rw [load_of_wordAt (env := lEnv c l d) (r := 0) (off := 24) hb.f24, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  refine ⟨⟨?_, (hk .rbp (by simp)).trans hb.rbp, hb.pRbx.of_agree fun i _ ↦ heq _,
    hb.pR12.of_agree fun i _ ↦ heq _, hb.pR13.of_agree fun i _ ↦ heq _,
    hb.pR14.of_agree fun i _ ↦ heq _, hb.pR15.of_agree fun i _ ↦ heq _,
    hb.pRbp.of_agree fun i _ ↦ heq _, hb.f24.of_agree fun i _ ↦ heq _, fun p hp ↦ ?_,
    (hk .rdi (by simp)).trans hb.rdi, (hk .rsi (by simp)).trans hb.rsi, (hk .rcx (by simp)).trans hb.rcx,
    fun a ha ↦ (heq a).trans (hb.same a ha), fun a ha ↦ by rw [heq]; exact hb.kept a ha,
    hm.df.trans hb.df⟩, ⟨?_, ?_, ?_⟩, hi.hl, by decide, by rw [hm.regs _ _ hrax]; rfl,
    fun l' hl' w' hw' hlt' ↦ ?_⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.F + BitVec.ofInt 64 0 = c.F
    simp
  · rw [← hb.ptrs p hp]
    simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact hk _ (by rcases hp with rfl | rfl | rfl | rfl <;> simp)
  · rw [hm.regs _ _ hr13, shl6, shl6]
    show (BitVec.ofNat 64 l <<< 6) <<< 6 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : l < 25 := hi.hl
    omega
  · rw [hm.regs _ _ hr15]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (lEnv c l d).vars 84 = BitVec.ofNat 64 l from rfl, ← BitVec.ofNat_add]
  · rw [hm.regs _ _ hr12, shl9]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h24, show (lEnv c l d).vars 84 = BitVec.ofNat 64 l from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : (25 * c.mm + l) * 512 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show 25 * c.mm + l < 2 ^ 64 by omega), show 2 ^ 9 = 512 from rfl,
      Nat.mod_eq_of_lt this]
  · rcases hlt' with hlt' | ⟨-, hw0⟩
    · exact (hi.runs l' hlt' w' hw').of_agree fun z _ i _ ↦ heq _
    · exact absurd hw0 (Nat.not_lt_zero _)

end

end

end ProverAsm.Witness.X64.BlockLanes
