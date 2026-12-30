module

public import ProverAsm.Runtime.X64.PoolInit.TurnNameWalks
public import ProverAsm.Runtime.X64.PoolInit.TurnTest

/-!
# The thread's name (x86-64)

- `to_format`: from the loop's head to `format_inner`'s call (`AtFormat`): the template `"parallel-{}"`, one argument, the
  thread's number, printed by `<usize as Display>::fmt`;
- `from_format`: from its return, the name a `String` at `224` of the frame: the name moved to `656`, `MIN` read: to `153`
  where it holds `0`, or to `231` with the default stack size, which it keeps.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- **At `format_inner`'s call.** -/
structure AtFormat [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (R : List Topo.Blk)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"
  ret : retOf st.data = Host.addrOf (k + 138)
  rsp : rspOf st.data = fb m
  rdi : reg st.data .rdi = fb m + BitVec.ofNat 64 224
  rsi : reg st.data .rsi = addrOf poolNameTemplateLabel
  rdx : reg st.data .rdx = fb m + BitVec.ofNat 64 248
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248
  words : FrameWords m st.data [(48, i), (248, (fb m + BitVec.ofNat 64 48).toNat), (256, (addrOf usizeFmtLabel).toNat)]
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] R st.data
  vals : StdVals 0 tb st.data.dmem

/-- The frame's words with the thread's number and its name, `n` bytes at `q` of capacity `cap`. -/
def nameWords (i cap : Nat) (q : BitVec 64) (n : Nat) : List (Nat × Nat) :=
  [(184, i), (656, cap), (664, q.toNat), (672, n)]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp q : BitVec 64} {off T i cap n : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk}

omit [Host] in
theorem nameWords_os : ∀ x ∈ nameWords i cap q n, x.1 ∈ nameOs := by simp [nameWords, nameOs]

/-- **From the loop's head to `format_inner`'s call.** -/
theorem to_format (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi64 : i < 2 ^ 64) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 126))
    (hi : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data) :
    Eventually (step1 Host.exe) (AtFormat k rt Sc σ c P tb off T m p wp i σ1 tbs σ1.live) st := by
  let env : Env := Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ 0) (Host.addrOf (k + 138)).toBitVec
  have hm : Match env turnHeadS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hi.rsp.trans (rsp8 rfl).symm, hi.r14, trivial⟩ trivial trivial trivial
  refine (turn_walk hp h hs hpc hi.turn hi.vals wU1 (env := env) (Us := []) (Rs := []) rfl rfl (fun r _ h ↦ h) nofun .nil
    nofun (fun _ _ ↦ not_inBlks_nil) hm (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; rfl) rfl wU1_ok (L := []) nofun nofun).mono fun st' ⟨lf, hlf, hh, hi1, hv1, _, _⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := wU1_regs
  have hm1 : Match env wU1.S0 st'.data := hh.1
  refine ⟨hh.2.2.1, hh.2.2.2, (hm1.regs _ _ g1).trans (ptr0_eval env 0), hm1.regs _ _ g2, hm1.regs _ _ g3,
    hm1.regs _ _ g4, (hm1.regs _ _ g6).trans hi.r13, hm1.regs _ _ g5, fun x hx ↦ ?_, hi1, hv1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact wordAt_leaf hm1 (r := 0) (o := 48) (n := 744) (v := .reg .r13) rfl (by decide) (by decide) hi64 hi.r13
      (wU1_words (48, .reg .r13) (by simp))
  · exact wordAt_leaf hm1 (r := 0) (o := 248) (n := 744) (v := .ptr 0 48) rfl (by decide) (by decide) (BitVec.isLt _)
      (ofNat_toNat64 _).symm (wU1_words (248, .ptr 0 48) (by simp))
  · exact wordAt_leaf hm1 (r := 0) (o := 256) (n := 744) (v := .label usizeFmtLabel) rfl (by decide) (by decide)
      (BitVec.isLt _) (ofNat_toNat64 _).symm (wU1_words (256, .label usizeFmtLabel) (by simp))

/-- **From `format_inner`'s return**: to `153` where no stack size is kept, or to `231` with the one kept. -/
theorem from_format (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 138)) (hr : rspOf st.data = fb m + 8#64)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 i) (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248)
    (h48 : WordAt st.data.dmem (fb m + BitVec.ofNat 64 48) 8 i)
    (hname : VecAt st.data.dmem (fb m + BitVec.ofNat 64 224) q cap n)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st.data) (hv : StdVals 0 tb st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ rspOf st'.data = fb m + 8#64 ∧
      reg st'.data .r14 = fb m + BitVec.ofNat 64 248 ∧
      NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R (nameWords i cap q n) st.data.dmem.get? st'.data ∧
      (st'.pc = Host.addrOf (k + 153) ∨
        st'.pc = Host.addrOf (k + 231) ∧ reg st'.data .r8 = BitVec.ofNat 64 spawnDefaultStack ∧
          WordAt st'.data.dmem (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1))) st := by
  have hmem : (addrOf spawnMinLabel, 8) ∈ spawnStatics tb := by simp [spawnStatics]
  have hmap : Mapped st.data.dmem (addrOf spawnMinLabel) 8 := hi.std_map hs hmem
  obtain ⟨n1, n2, n3, -⟩ := hname
  have n2 : WordAt st.data.dmem (fb m + BitVec.ofNat 64 232) 8 q.toNat := by
    have : fb m + BitVec.ofNat 64 224 + 8#64 = fb m + BitVec.ofNat 64 232 := addr_add _ 224 8
    rwa [this] at n2
  have n3 : WordAt st.data.dmem (fb m + BitVec.ofNat 64 240) 8 n := by
    have : fb m + BitVec.ofNat 64 224 + 16#64 = fb m + BitVec.ofNat 64 240 := addr_add _ 224 16
    rwa [this] at n3
  let env : Env := Env.ofMachine st.data [(fb m, 744), (addrOf spawnMinLabel, 8)] (fun j ↦ if j = 0 then BitVec.ofNat 64 i
    else if j = 1 then BitVec.ofNat 64 cap else if j = 2 then q else if j = 3 then BitVec.ofNat 64 n
    else BitVec.ofNat 64 (wordOf st.data.dmem (addrOf spawnMinLabel) 8)) 0
  have hm : Match env namedS st.data := by
    have hb : Match env (init [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(spawnMinLabel, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, h14, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    refine ((((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
    · exact known_word (x := i) h48 (by decide) rfl
    · exact known_word (x := cap) n1 (by decide) rfl
    · exact known_word (x := q.toNat) n2 (by decide) (ofNat_toNat64 q).symm
    · exact known_word (x := n) n3 (by decide) rfl
    · exact known_word (wz ⟨hmap, rfl⟩) (by decide) rfl
  refine (turn_walk0 hp h hs hpc hi wU2 (env := env) (Us := [(addrOf spawnMinLabel, 8)]) (Rs := []) rfl rfl
    (fun r _ h ↦ h) (fun b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact ⟨.inr hmem, show 0 < 8 by decide⟩) (List.pairwise_singleton _ _)
    nofun hm (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) rfl wU2_ok (L := []) nofun nofun).mono
    fun st' ⟨lf, hlf, hh, hi1, _, hso⟩ ↦ ?_
  have kept : ∀ S ∈ [wU2.S0, wU2.S1], Match env S st'.data → ∀ {x : Nat}, WordAt st.data.dmem (addrOf spawnMinLabel) 8 x →
      WordAt st'.data.dmem (addrOf spawnMinLabel) 8 x := fun S hS hm1 x hw ↦ by
    have := word_kept hm1 (r := 1) (o := 0) (n := 8) rfl (by decide) (wU2_min S hS) (wz hw)
    rwa [BitVec.add_zero] at this
  have vals : ∀ S ∈ [wU2.S0, wU2.S1], Match env S st'.data → StdVals 0 tb st'.data.dmem := fun S hS hm1 ↦
    vals_min hs hso hv (hv.min.imp (kept S hS hm1) (kept S hS hm1))
  have words : ∀ S ∈ [wU2.S0, wU2.S1], Match env S st'.data → FrameWords m st'.data (nameWords i cap q n) :=
    fun S hS hm1 x hx ↦ by
      have hw := wU2_words S hS
      simp only [nameWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact wordAt_leaf hm1 (r := 0) (o := 184) (n := 744) (v := .var 0) rfl (by decide) (by decide) (wordAt_lt h48) rfl
          (hw (184, .var 0) (by simp))
      · exact wordAt_leaf hm1 (r := 0) (o := 656) (n := 744) (v := .var 1) rfl (by decide) (by decide) (wordAt_lt n1) rfl
          (hw (656, .var 1) (by simp))
      · exact wordAt_leaf hm1 (r := 0) (o := 664) (n := 744) (v := .var 2) rfl (by decide) (by decide) q.isLt
          (ofNat_toNat64 q).symm (hw (664, .var 2) (by simp))
      · exact wordAt_leaf hm1 (r := 0) (o := 672) (n := 744) (v := .var 3) rfl (by decide) (by decide) (wordAt_lt n3) rfl
          (hw (672, .var 3) (by simp))
  have text : ∀ q, InBlks Bs q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hi.blk_std h hs hso (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hmem) hq
  obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6, g7⟩ := wU2_regs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact ⟨(hh.1.regs _ _ g1).trans (rsp8 rfl), hh.1.regs _ _ g2,
      ⟨hi1, vals _ (by simp) hh.1, words _ (by simp) hh.1, (hh.1.regs _ _ g3).trans h13, text⟩, .inl hh.2.2⟩
  · refine ⟨(hh.1.regs _ _ g4).trans (rsp8 rfl), hh.1.regs _ _ g5,
      ⟨hi1, vals _ (by simp) hh.1, words _ (by simp) hh.1, (hh.1.regs _ _ g6).trans h13, text⟩, .inr ⟨hh.2.2, ?_⟩⟩
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (wordOf st.data.dmem (addrOf spawnMinLabel) 8))
      (BitVec.ofNat 64 (wordOf st.data.dmem (addrOf spawnMinLabel) 8))) (BitVec.ofNat 64 0) = false := hh.2.1.1
    have h8 : reg st'.data .r8 = BinOp.apply .sub .W64 (BitVec.ofNat 64 (wordOf st.data.dmem (addrOf spawnMinLabel) 8))
      (BitVec.ofNat 64 1) := hh.1.regs _ _ g7
    rcases hv.min with h0 | h1
    · rw [h0.2] at hc
      exact absurd hc (by decide)
    · refine ⟨?_, kept _ (by simp) hh.1 h1⟩
      rw [h8, h1.2]
      decide

end

#guard_axioms to_format
#guard_axioms from_format

end ProverAsm.Runtime.X64.PoolInit
