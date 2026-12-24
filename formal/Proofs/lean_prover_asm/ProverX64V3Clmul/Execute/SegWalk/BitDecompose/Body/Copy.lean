module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: its `put` as a `PutKit` copy

The loop's cuts from `ensure(t)` to `put` done as a `PutKit` copy (`cuts`, `cuts_ok`: the not-own
flag and the events' length in R14, `grow_one<Event>` back at `gret`, the value at `528(%rsp)`,
the frame words `48(%rsp)`, `192` 16-aligned), its walks' leaves each of `PutKit.Run`'s kinds
(`walks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts Walks WalkOf)
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose (jt)

@[expose] public section

/-- The frame words the loop's cuts state 16-aligned: `48(%rsp)`, `192(%rsp)`. -/
def alOs : List Nat := [56, 200]

/-- The loop's `put` as a `PutKit` copy. -/
def cuts : Cuts where
  ens := ens
  pgSlot := pgSlot
  cell := cell
  stored := stored
  ret := gret
  grow := grow
  evSlot := evSlot
  linked := linked
  afterSpread := afterSpread
  exit := exit
  D := dirtyRs
  vo := 528

end

public section

theorem cuts_ok : cuts.Ok alOs where
  ens := ⟨rfl, rfl, rfl⟩
  ensB := rfl
  ensR := rfl
  pg := ⟨rfl, rfl, rfl⟩
  pgA := rfl
  pgB := rfl
  cell := ⟨rfl, rfl, rfl⟩
  cellA := rfl
  cellB := rfl
  cellD := rfl
  covConf := ok_CX1.2
  covSame := by
    have h := ok_CX1.2
    rw [List.all_append, Bool.and_eq_true] at h
    exact h.1
  stored := ⟨rfl, rfl, rfl⟩
  storedA := rfl
  storedB := rfl
  storedR := rfl
  ret := ⟨rfl, rfl, rfl⟩
  retA := rfl
  grow := ⟨rfl, rfl, rfl⟩
  growA := rfl
  ev := ⟨rfl, rfl, rfl⟩
  evA := rfl
  evB := rfl
  linked := ⟨rfl, rfl, rfl⟩
  linkedA := rfl
  linkedB := rfl
  linkedR := rfl
  vo := by decide
  val := fun _ hw ↦ List.mem_append_right frameWords hw
  after := ⟨rfl, rfl, rfl⟩
  afterA := rfl
  exit := ⟨rfl, rfl, rfl⟩
  exitA := rfl

/-- **The loop's walks**, each leaf of its kind. -/
theorem walks : Walks cuts jt where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, ok_N_regs.1, ok_NO.1, ok_NO.2.1, ok_NO.2.2.1,
        ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, ok_NP2.1, ok_NP2.2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, ok_N_regs.1, ok_NO.1, ok_NO.2.1, ok_NO.2.2.1,
        ok_NO.2.2.2.1, ok_NO.2.2.2.2.1, ok_NO.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, ok_NP2.1, ok_NP2.2⟩),
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, ok_N_regs.2.2.2.2.1⟩,
        ok_N_regs.2.2.2.2.2.1, ok_N_regs.2.2.2.2.2.2, ok_NP4.1, ok_NP4.2⟩), trivial⟩
  p := .of wP ⟨⟨rfl, _, ok_P_rax, ok_PC.1, ok_PC.2⟩, trivial⟩
  c := .of wC
    ⟨.inl ⟨rfl, by decide +kernel, _, ok_C_r12, ok_CT.1, ok_CT.2, ok_C_store.1,
        ok_C_store.2.1, ok_C_store.2.2.1, ok_C_store.2.2.2, ok_C_keep⟩,
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX1.1, ok_C_ab.1⟩),
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX2, ok_C_ab.2.1⟩),
      .inr (.inr ⟨rfl, by decide +kernel, ok_CX3, ok_C_same⟩),
      .inr (.inl ⟨rfl, by decide +kernel, ok_CX4, ok_C_ab.2.2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, ok_T_r14.1, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, ok_T_r14.2, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inr (.of wR ⟨⟨rfl, ok_RG.1, ok_RG.2⟩, trivial⟩)
  g := .of wG ⟨⟨rfl, _, _, ok_G_regs.1, ok_G_regs.2, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wV ⟨⟨rfl, ok_VL.1, ok_VL.2, ok_V_push⟩, trivial⟩
  l := .of wL
    ⟨.inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ok_LS.2.2.2.2.2.1, ok_LS.2.2.2.2.2.2⟩,
      .inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩, trivial⟩
  a := .of wS ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
