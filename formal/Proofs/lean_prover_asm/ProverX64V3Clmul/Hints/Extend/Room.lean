module

public import ProverX64V3Clmul.Hints.Extend.Geo
public import ProverX64V3Clmul.Pool.Basic

/-!
# `GPow::extend`: a stride with room for it

`room_step`: from the loop's head, the strides with room for one more, `b7`, `b8` and `b5` (the
product, its store, the length) to `insert`'s call, then `insert_step`.

The walk's environment (`envA`): region 0 the frame, 1 the `GPow`, 2 the last stride, 3 the next
stride's slot, 4 the lookup.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend ProverAsm.FieldE

public section

theorem eltAt_toNat {h : GPowHdr} (hb : h.strides.toNat + 8 * h.cap.toNat ≤ 2 ^ 64) {j : Nat}
    (hj : j < h.cap.toNat) : (eltAt h j).toNat = h.strides.toNat + 8 * j :=
  toNat_add_of_lt (by omega)

theorem align_lt {x : BitVec 64} (h : x.toNat % 16 = 0) : (x &&& BitVec.ofNat 64 15).toNat < 1 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

variable [Kraken.Labels]

theorem alignAt_eval {env : Env} {r o : Nat} (h : (env.base r + BitVec.ofNat 64 o).toNat % 16 = 0) :
    ((alignFactAt r o 16).1.eval env).toNat < (alignFactAt r o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_natCast]
  exact align_lt h

theorem align_eval {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact align_lt h

/-- A load of a word. -/
theorem load_word {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    (Sym.load r off 8).eval env = BitVec.ofNat 64 v := by
  show env.load r off 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

variable {c : Call}

/-- The frame's alignment: `base + o` is 16-aligned for `o ≡ 8 [16]`. -/
theorem Ctx.base_align (C : Ctx c) {o : Nat} (ho : o % 16 = 8) (ho' : o < 120) :
    (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o).toNat % 16 = 0 := by
  have := C.base_toNat
  have := C.align
  have := C.T
  have := C.N_ge
  have := C.top
  rw [toNat_add_of_lt (by omega)]
  omega

/-- `r12`'s stride. -/
@[expose] def lastJ (c : Call) (i : Nat) : Nat := c.len0 - 1 + i

omit [Kraken.Labels] in
theorem lastJ_succ {c : Call} {i : Nat} (hL : 0 < c.len0) : lastJ c i + 1 = c.len0 + i := by
  unfold lastJ; omega

/-- The walk's environment with room. -/
abbrev envA (c : Call) (h : GPowHdr) (i : Nat) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(stackBelow c.m0 extendFrame, 120), (c.a, gpowBytes), (eltAt h (lastJ c i), 8),
    (eltAt h (lastJ c i + 1), 8), (addrOf lookupLabel, 16)] (fun _ ↦ 0) ret

/-- A stride's word, from the table. -/
theorem stride_word {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) {j : Nat} (hj : j < t.strides.size) :
    WordAt d.dmem (eltAt h j) 8 (t.strides[j]!).lane.toNat := by
  rw [getElem!_pos t.strides j hj]
  exact cr.gp.2.2.1 j hj

omit [Kraken.Labels] in
theorem kOf_stride (s : K) : kOf (BitVec.ofNat 64 s.lane.toNat) = s := by
  show kOf (BitVec.ofNat 64 s.lane.toBitVec.toNat) = s
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact kOf_lane s

/-- The frame's bytes are mapped along the run. -/
theorem Carry.frame_mapped (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) : Mapped d.dmem (stackBelow c.m0 extendFrame) 120 := fun j hj ↦ by
  have := (frame_word C (o := 0) (i := j) (by omega)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact cr.stk_mapped C this

/-- **`envA` is well formed**, with room for the stride. -/
theorem envA_wf (C : Ctx c) {σ : RtState} {h : GPowHdr} {i : Nat} {d : MachineData}
    (cr : Carry c σ h (c.ext i) d)
    (hroom : c.len0 + i < h.cap.toNat) (hL : 0 < c.len0) (ret : BitVec 64) :
    (envA c h i d ret).WF := by
  have G := cr.geo C
  have hb := C.base_toNat
  have hsb := strides_mem h (c.ext i)
  obtain ⟨-, hsm, -⟩ := cr.live _ hsb
  have hJ := lastJ_succ (i := i) hL
  have e1 : (h.strides + BitVec.ofNat 64 (8 * lastJ c i)).toNat =
      h.strides.toNat + 8 * lastJ c i := eltAt_toNat G.b_nw (by omega)
  have e2 : (h.strides + BitVec.ofNat 64 (8 * (lastJ c i + 1))).toNat =
      h.strides.toNat + 8 * (lastJ c i + 1) := eltAt_toNat G.b_nw (by omega)
  have hlk := cr.lookup C
  refine Env.wf_of ⟨⟨cr.frame_mapped C, by unfold NoWrap; rw [hb]; have := G.top; omega⟩,
    ⟨fun j hj ↦ cr.fr.1 _ (C.heap.2.1 j hj), C.a_noWrap⟩, ⟨fun j hj ↦ ?_, ?_⟩, ⟨fun j hj ↦ ?_, ?_⟩,
    ⟨fun j hj ↦ by
      show (d.dmem.get? (addrOf lookupLabel + BitVec.ofNat 64 j)).isSome = true
      rw [hlk j (by simpa [Field.Inv.spillBytes] using hj)]; rfl, G.lk_nw⟩, trivial⟩ ?_
  · rw [add_off]; exact hsm _ (by omega)
  · unfold NoWrap; rw [e1]; have := G.b_nw; omega
  · rw [add_off]; exact hsm _ (by omega)
  · unfold NoWrap; rw [e2]; have := G.b_nw; omega
  · have := G.stk_a; have := G.stk_b; have := G.a_b; have := G.lk_stk; have := G.lk_a
    have := G.lk_b; have := G.T; have := G.N_ge
    simp only [envA, eltAt, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Apart,
      hb, IsEmpty.forall_iff, implies_true]
    have hg : gpowBytes = 648 := rfl
    generalize (h.strides + BitVec.ofNat 64 (8 * lastJ c i)).toNat = F1 at e1 ⊢
    generalize (h.strides + BitVec.ofNat 64 (8 * (lastJ c i + 1))).toNat = F2 at e2 ⊢
    omega

end

end ProverX64V3Clmul.Hints.ExtendProof
