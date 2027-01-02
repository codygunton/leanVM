module

public import ProverAsm.Whir.Rec.Zero.SumFree
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Whir.Open.Calls.Malloc
public import ProverAsm.Whir.Open.Copy
public import ProverAsm.Whir.Open.Free
public import ProverAsm.Whir.Rec.Zero.BodyWalk
import all ProverAsm.Whir.Rec.Zero.SumWalks
import ProverAsm.Whir.Open.Calls.Swap
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.EntryKit
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The block for the sum of the rows, with zeros (x86-64)

`sum_start`: from 411 to 503, a block of `N` elements is allocated and holds zeros, or `malloc` has refused it.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt BdStay bd_of ck_walk Seen ghosts frameReg frame_slot own_live own_eq own_nodup addW andW got_seen got_at malloc_step fill_step block_lent spot_block fr_out own_out ps_out)
open ProverAsm.Commit.X64.Keep (add_nat eq_nat ult_nat sub_nat)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem site_sums : (426, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by heavy_decide

/-- `24 N`, as the code makes it. -/
theorem bytes24 (N : Nat) : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * N) := by
  rw [mul_nat, mul_nat, add_nat]
  congr 1
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {out : BitVec 64} {n N : Nat} {R : MachineState → Prop}

/-- **The state at the loop over the rows** (503), from the state `m1` at 411. -/
@[expose] def SumReady (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (own : List (BitVec 64 × Nat)) (p : BitVec 64) (N n : Nat) (out : BitVec 64) (m1 m : MachineData) : Prop :=
  CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' ((p, 24 * N) :: own) m ∧ BdStay m0 recFrame ps [(464, 472)] own m1.dmem m.dmem ∧ Els m.dmem p N (fun _ ↦ 0) ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ FrWord m0 464 N m ∧
    reg m .rbx = p ∧ reg m .r12 = BitVec.ofNat 64 N ∧ reg m .r13 = BitVec.ofNat 64 n ∧ reg m .r10 = out ∧ reg m .r8 = BitVec.ofNat 64 0 ∧ reg m .rbp = out + BitVec.ofNat 64 (24 * n)

/-- **The last element is cleared**, all before it being 0: both leaves that go to the loop. -/
theorem last_zero (H : Home rt S σ T pool wp tb cell sc blocks ps m0) {c c' : MachineData} {p : BitVec 64} (ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' ((p, 24 * N) :: own) c) (h0 : 0 < N)
    (hz : ∀ i < 24 * (N - 1), c.dmem.get? (p + BitVec.ofNat 64 i) = some 0) {A : Cut2} {g : Nat → BitVec 64} (h1 : (A.regions g)[1]? = some (p + BitVec.ofNat 64 (24 * (N - 1)), 24)) {SS : SState} (hm : Match (A.envAt k g c) SS c')
    (hS : wal SS 1 = true ∧ ∀ l < 3, wok SS 1 (8 * l) = true ∧ wat SS 1 (8 * l) = .lit 0) (h3 : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (p + BitVec.ofNat 64 (24 * (N - 1))) 24 q → c'.dmem.get? q = c.dmem.get? q) : Els c'.dmem p N fun _ ↦ 0 := by
  have hw : NoWrap p (24 * N) := (own_live ck List.mem_cons_self).2.1
  intro i hi l hl t ht
  by_cases hlt : i < N - 1
  · rw [off_add, h3 _ (ck.own_stk H List.mem_cons_self (inRange_lt' (by show _ < 24 * N; omega))) fun hx ↦ ?_, hz _ (by omega), ProverX64V3Clmul.Whir.ChunkWalk.limb_zero]
    · interval_cases t <;> rfl
    · have hw2 : NoWrap (p + BitVec.ofNat 64 (24 * (N - 1))) 24 := by unfold NoWrap at hw ⊢; rw [ProverX64V3Clmul.Whir.ChunkWalk.toNat_off (n := 24 * N) (by unfold NoWrap; exact hw) (by omega)]; omega
      rw [inRange_iff hw2, ProverX64V3Clmul.Whir.ChunkWalk.toNat_off hw (by omega), ProverX64V3Clmul.Whir.ChunkWalk.toNat_off hw (by omega)] at hx
      omega
  · obtain rfl : i = N - 1 := by omega
    have := wrote8 hm h1 (o := 8 * l) (by omega) (by omega) hS.1 (hS.2 l hl).1 t ht
    rw [(hS.2 l hl).2, off_add, off_add] at this
    rw [off_add, ProverX64V3Clmul.Whir.ChunkWalk.limb_zero, Nat.add_assoc, this]
    rfl

/-- **The block for the sum**: from 411 to 503. -/
theorem sum_start (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hpl : Placed recCode k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1) (ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (h0 : 0 < N) (hN : 24 * N < 2 ^ 63) (hn : 0 < n) (hn2 : n < 2 ^ 32)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 N) (r13 : reg st.data .r13 = BitVec.ofNat 64 n) (w536 : FrWord m0 536 384307168202282325 st.data) (w176 : FrWord m0 176 (24 * n) st.data) (w224 : FrWord m0 224 out.toNat st.data)
    (hpc : st.pc = Host.addrOf (k + 411)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' p, SumReady rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' own p N n out st.data st'.data → st'.pc = Host.addrOf (k + 503) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have smal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have sset : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
  have gots : ∀ {σ' : RtState} {own : List (BitVec 64 × Nat)} {m : MachineData} {l : Label}, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m → l ∈ runtimeSyms →
      ProverAsm.Runtime.WordAt m.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat := fun {_ _ _ l} ck hl ↦ by
    rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _]
    exact ((got_at ck).1 _ hl).1
  have sp : ∀ {A : Cut2} {g : Nat → BitVec 64} {σ' : RtState} {own : List (BitVec 64 × Nat)} {m : MachineData}, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m → (A.regions g)[0]? = some (frameReg m0 recFrame 8) →
      rspOf m = (Sym.ptr 0 8).eval (A.envAt k g m) := fun ck h ↦ (show rspOf _ = _ from ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr h 0).symm)
  have out0 : ∀ {bs : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {d d' : DataMem}, BdStay m0 recFrame ps L (bs.filter (· ∉ ([] : List (BitVec 64 × Nat)))) d d' → BdStay m0 recFrame ps L bs d d' := fun h ↦
    ⟨h.frame, h.own.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, decide_eq_true List.not_mem_nil⟩, h.state⟩
  have WW : ∀ {A : Cut2} {g : Nat → BitVec 64} {m : MachineData} {lf : Leaf} {c : MachineState} {o : Nat} {v : Sym} {u : Nat}, lf.Holds (A.envAt k g m) k c → (A.regions g)[0]? = some (frameReg m0 recFrame 8) → hasWord A lf.S 0 (o + 8) v = true →
      (v.eval (A.envAt k g m)).toNat = u → FrWord m0 o u c.data := fun {A g m _ _ o v _} hl h h2 e ↦ by
    have : ProverAsm.Runtime.WordAt _ _ 8 (v.eval (A.envAt k g m)).toNat := leaf_word hl.1 h2 h
    rw [e] at this
    have e2 : rspOf m0 - BitVec.ofNat 64 (recFrame + 8) + BitVec.ofNat 64 (o + 8) = slot m0 recFrame o := frame_slot (n := 8) o
    exact Eq.mp (congrArg (fun x ↦ ProverAsm.Runtime.WordAt _ x 8 _) e2) this
  let g := ghosts m0 recFrame [BitVec.ofNat 64 N, gotAddr "malloc"]
  refine ck_walk (rs := [(gotAddr "malloc", 8)]) (g := g) H hS hAr hpl ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSa (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ got_seen H hG ck smal) (List.pairwise_singleton _ _) hpc ?_ ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, rfl, trivial, trivial⟩ hr ⟨fun s1 hl _ _ ↦ ?_, fun s1 hl hr1 K ↦ ?_, fun s1 hl _ _ ↦ ?_, trivial⟩
  · intro q hq
    simp only [atSa, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [sp ck rfl, r12]
  · intro w hw
    simp only [atSa, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ProverAsm.Whir.Open.fr_word (n := 8) w536
    · exact gots ck smal
  · intro q hq
    rw [List.mem_singleton.mp hq]
    rfl
  · exfalso
    have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))
      (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [bytes24, andW, eq_nat (by omega) (by decide), decide_eq_true_eq] at e
    omega
  · obtain ⟨a1, a2, -⟩ := K (o := 0) (f' := recFrame + 8) [(0, 0, 8)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; exact ⟨rfl, by show 8 + 40 ≤ recFrame; decide⟩)
    have a2 := out0 a2
    have hdi : reg s1.data .rdi = BitVec.ofNat 64 (24 * N) := (hl.1.regs .rdi _ rfl).trans (bytes24 N)
    refine malloc_step (F := recFrame) (n := 8) (N := 24 * N) H hAr hmal hSr (by decide) (by decide) a1 hl.2.2.1 (by rw [hdi, nat64 (by omega)]) (by omega) hr1 fun s2 σ2 hpc2 hsp2 ⟨hsv, hf2, hs2, hps2⟩ hr12 hr2 hcase ↦ ?_
    have b2 : BdStay m0 recFrame ps [(464, 472)] own st.data.dmem s2.data.dmem := (a2.trans ⟨hf2, hs2, hps2⟩).weaken (fun _ h ↦ h) (by decide)
    have p2 : s2.pc = Host.addrOf (k + 427) := hpc2.trans hl.2.2.2
    have q12 : reg s2.data .r12 = BitVec.ofNat 64 N := (hsv .r12 rfl).trans (hl.1.regs .r12 (.var 18) rfl)
    have q13 : reg s2.data .r13 = BitVec.ofNat 64 n := (hsv .r13 rfl).trans ((hl.1.regs .r13 (.reg .r13) rfl).trans r13)
    have q15 : reg s2.data .r15 = BitVec.ofNat 64 (24 * N) := (hsv .r15 rfl).trans ((hl.1.regs .r15 _ rfl).trans (bytes24 N))
    obtain ⟨p, hp⟩ : ∃ p, reg s2.data .rax = p := ⟨_, rfl⟩
    obtain ⟨own2, ck2, hsub, hax, hrf⟩ : ∃ own2, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines' own2 s2.data ∧ (∀ b ∈ own, b ∈ own2) ∧ ((p = 0 ∨ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ own2 = (p, 24 * N) :: own) ∧ (p = 0 → Host.refuses)) := by
      rw [hp] at hcase
      rcases hcase with ⟨e, hrf, hk2⟩ | ⟨e, hal, -, hk2⟩
      · exact ⟨_, hk2, fun _ h ↦ h, .inl e, fun _ ↦ hrf⟩
      · exact ⟨_, hk2, fun _ h ↦ List.mem_cons_of_mem _ h, .inr ⟨e, hal 3 (by decide) (by omega), rfl⟩, fun h ↦ absurd h e⟩
    -- From the last element's store on, by either way.
    have go : ∀ {k' : Nat} {c : MachineState}, p ≠ 0 → p.toNat % 8 = 0 → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines' ((p, 24 * N) :: own) c.data → BdStay m0 recFrame ps [(464, 472)] own st.data.dmem c.data.dmem →
        (∀ i < 24 * (N - 1), c.data.dmem.get? (p + BitVec.ofNat 64 i) = some 0) → FrWord m0 464 N c.data → reg c.data .r12 = BitVec.ofNat 64 N → reg c.data .r13 = BitVec.ofNat 64 n →
        (k' = 480 ∧ N = 1 ∧ reg c.data .rbx = p ∨ k' = 440 ∧ reg c.data .rbx = p ∧ reg c.data .r15 = BitVec.ofNat 64 (24 * N)) → c.pc = Host.addrOf (k + k') → Reaches s0 c → Eventually (step1 Host.exe) R c := by
      intro k' c hp0 hal ckc bc hz wc c12 c13 hk pcc hrc
      have hPm : (p, 24 * N) ∈ (p, 24 * N) :: own := List.mem_cons_self
      have hnd := own_nodup ckc
      have inl : ∀ q, InRange (p + BitVec.ofNat 64 (24 * (N - 1))) 24 q → InRange p (24 * N) q := fun q hq ↦ range_part (o := 24 * (N - 1)) (by omega) hq
      have seen : Seen S m0 8 c.data.dmem (p + BitVec.ofNat 64 (24 * (N - 1)), 24) := (bd_of H hS (by decide) ckc).seen H hAr hPm (o := 24 * (N - 1)) (n := 24) (by omega) (by decide)
      have v176 : FrWord m0 176 (24 * n) c.data := bc.frame.word (by decide) (by decide) w176
      have v224 : FrWord m0 224 out.toNat c.data := bc.frame.word (by decide) (by decide) w224
      -- What the leaf that goes to the loop leaves.
      have fin : ∀ {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {c' : MachineState}, (A.regions g)[1]? = some (p + BitVec.ofNat 64 (24 * (N - 1)), 24) → lf.Holds (A.envAt k g c.data) k c' →
          (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = recFrame + 8 → writesWithin lf.S lim = true →
            (∀ p' ∈ lim, (p'.1 = 0 ∧ p'.2.2 + 40 ≤ recFrame) ∨ (p'.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p'.1]? = some (b, n) → p'.2.2 ≤ n ∧ ∃ b' ∈ [(p, 24 * N)], ∀ q, InRange b n q → InRange b'.1 b'.2 q)) →
            CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ2 lines' ((p, 24 * N) :: own) c'.data ∧ BdStay m0 recFrame ps (frOf lim) (((p, 24 * N) :: own).filter (· ∉ [(p, 24 * N)])) c.data.dmem c'.data.dmem ∧
              ∀ q, ¬ scratchRet m0 S q → (∀ p' ∈ lim, p'.1 ≠ 0 → ∀ b n, (A.regions g)[p'.1]? = some (b, n) → ¬ InRange b n q) → c'.data.dmem.get? q = c.data.dmem.get? q) →
          lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [(1, 0, 24)] = true ∧ (wal lf.S 1 = true ∧ ∀ l < 3, wok lf.S 1 (8 * l) = true ∧ wat lf.S 1 (8 * l) = .lit 0) →
          reg c'.data .rbx = p → reg c'.data .r12 = BitVec.ofNat 64 N → reg c'.data .r13 = BitVec.ofNat 64 n → reg c'.data .r10 = out → reg c'.data .r8 = BitVec.ofNat 64 0 → reg c'.data .rbp = out + BitVec.ofNat 64 (24 * n) →
          SumReady rt S σ T pool wp tb cell sc blocks ps m0 σ2 lines' own p N n out st.data c'.data := by
        intro A g lf c' h1 hl K ⟨x1, x2, x3⟩ e1 e2 e3 e4 e5 e6
        obtain ⟨d1, d2, d3⟩ := K (o := 8) (f' := recFrame) [(1, 0, 24)] x1 (by omega) x2 fun q hq ↦ .inr (by
          rw [List.mem_singleton.mp hq]
          refine ⟨by decide, fun b n hb ↦ ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
          exact ⟨Nat.le_refl _, _, List.mem_singleton_self _, inl⟩)
        have d2 : BdStay m0 recFrame ps [] own c.data.dmem c'.data.dmem := d2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, decide_eq_true fun e ↦ (List.nodup_cons.mp hnd).1 (List.mem_singleton.mp e ▸ hb)⟩) (by decide)
        refine ⟨d1, (bc.trans d2).weaken (fun _ h ↦ h) (by decide), last_zero H ckc h0 hz h1 hl.1 x3 fun q hq hq' ↦ d3 q hq fun p' hp' _ b n hb ↦ ?_, hp0, hal, d2.frame.word rfl (by decide) wc, e1, e2, e3, e4, e5, e6⟩
        rw [List.mem_singleton.mp hp'] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
        exact hq'
      have en : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = false := by
        rw [andW, eq_nat (by omega) (by decide), decide_eq_false_iff_not]; omega
      have eN : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N)) (BitVec.ofNat 64 0) = false := by
        rw [andW, eq_nat (by omega) (by decide), decide_eq_false_iff_not]; omega
      have ebp : BinOp.apply .add .W64 out (BitVec.ofNat 64 (24 * n)) = out + BitVec.ofNat 64 (24 * n) := addW _ _
      have word : ∀ {A : Cut2} {g : Nat → BitVec 64} {o v : Nat} {s : Sym}, (A.regions g)[0]? = some (frameReg m0 recFrame 8) → FrWord m0 o v c.data → (s.eval (A.envAt k g c.data)).toNat = v →
          ProverAsm.Runtime.WordAt c.data.dmem ((A.envAt k g c.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (s.eval (A.envAt k g c.data)).toNat := fun {A g o v s} h hw e ↦ by
        rw [e, show (A.envAt k g c.data).base 0 = (frameReg m0 recFrame 8).1 from congrArg (fun o ↦ (o.map (·.1)).getD 0) h]
        exact ProverAsm.Whir.Open.fr_word (n := 8) hw
      rcases hk with ⟨rfl, hN1, cbx⟩ | ⟨rfl, cbx, c15⟩
      · let g := ghosts m0 recFrame [BitVec.ofNat 64 N, p + BitVec.ofNat 64 (24 * (N - 1)), BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), out]
        have hb1 : p + BitVec.ofNat 64 (24 * (N - 1)) + BitVec.ofNat 64 0 = p := by rw [hN1]; exact (BitVec.add_zero _).trans (BitVec.add_zero _)
        refine ck_walk (rs := [(p + BitVec.ofNat 64 (24 * (N - 1)), 24)]) (g := g) H hS hAr hpl ckc (by decide) [(p, 24 * N)] (fun _ hx ↦ List.mem_singleton.mp hx ▸ hPm) wSq (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
          (fun r hr ↦ List.mem_singleton.mp hr ▸ seen) (List.pairwise_singleton _ _) pcc ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial⟩ hrc
          ⟨fun c' hl' _ _ ↦ absurd (eN.symm.trans hl'.2.1.2.1) (by decide), fun c' hl' _ _ ↦ absurd (eN.symm.trans hl'.2.1.2.1) (by decide), fun c' hl' _ _ ↦ absurd (en.symm.trans hl'.2.1.1) (by decide), fun c' hl' hrc' K' ↦ ?_, trivial⟩
        · intro q hq
          simp only [atSq, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          exacts [sp ckc rfl, cbx.trans hb1.symm, c12, c13]
        · intro w hw
          simp only [atSq, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          exacts [word rfl v176 (nat64 (by omega)), word rfl v224 rfl]
        · exact cont c' σ2 p (fin (g := g) rfl hl' K' (by decide +kernel) ((hl'.1.regs .rbx (.ptr 1 0) rfl).trans hb1) (hl'.1.regs .r12 (.var 18) rfl) (hl'.1.regs .r13 (.var 20) rfl) (hl'.1.regs .r10 (.var 22) rfl) (hl'.1.regs .r8 (.lit 0) rfl)
            ((hl'.1.regs .rbp (.bin .add .W64 (.var 22) (.var 21)) rfl).trans ebp)) hl'.2.2 hrc'
      · let g := ghosts m0 recFrame [0, p + BitVec.ofNat 64 (24 * (N - 1)), p, BitVec.ofNat 64 (24 * N), BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), out]
        refine ck_walk (rs := [(p + BitVec.ofNat 64 (24 * (N - 1)), 24)]) (g := g) H hS hAr hpl ckc (by decide) [(p, 24 * N)] (fun _ hx ↦ List.mem_singleton.mp hx ▸ hPm) wSc (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
          (fun r hr ↦ List.mem_singleton.mp hr ▸ seen) (List.pairwise_singleton _ _) pcc ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ?_ ⟨trivial, trivial, trivial⟩ hrc
          ⟨fun c' hl' _ _ ↦ absurd (en.symm.trans hl'.2.1.1) (by decide), fun c' hl' hrc' K' ↦ ?_, trivial⟩
        · intro q hq
          simp only [atSc, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          exacts [sp ckc rfl, cbx, c15, c13]
        · intro w hw
          simp only [atSc, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          exacts [word rfl v176 (nat64 (by omega)), word rfl v224 rfl]
        · intro q hq
          rw [List.mem_singleton.mp hq]
          show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BinOp.apply .add .W64 p (BitVec.ofNat 64 (24 * N))) = p + BitVec.ofNat 64 (24 * (N - 1)) + 0#64
          rw [addW, addW, BitVec.add_zero, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
          refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        · exact cont c' σ2 p (fin (g := g) rfl hl' K' (by decide +kernel) (hl'.1.regs .rbx (.var 20) rfl) ((hl'.1.regs .r12 (.reg .r12) rfl).trans c12) (hl'.1.regs .r13 (.var 22) rfl) (hl'.1.regs .r10 (.var 24) rfl) (hl'.1.regs .r8 (.lit 0) rfl)
            ((hl'.1.regs .rbp (.bin .add .W64 (.var 24) (.var 23)) rfl).trans ebp)) hl'.2.2 hrc'
    let g2 := ghosts m0 recFrame [BitVec.ofNat 64 N, gotAddr "memset", p, BitVec.ofNat 64 (24 * N)]
    refine ck_walk (s0 := s2) (rs := [(gotAddr "memset", 8)]) (g := g2) H hS hAr hpl ck2 (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSb (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
      (fun r hr ↦ List.mem_singleton.mp hr ▸ got_seen H hG ck2 sset) (List.pairwise_singleton _ _) p2 ?_ ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 K3 ↦ ?_, fun s3 hl3 hr3 K3 ↦ ?_, fun s3 hl3 hr3 K3 ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSb, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [sp ck2 rfl, q12, hp, q15]
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact gots ck2 sset
    · intro q hq
      rw [List.mem_singleton.mp hq]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = true := hl3.2.1.1
      rw [andW] at e
      have h9 : reg s2.data .rax = 0 := hp.trans ((ProverAsm.Whir.Rec.Weights.is_eq e).mpr rfl)
      obtain ⟨c1, -, -⟩ := K3 (o := 8) (f' := recFrame) [] rfl (by omega) (by decide +kernel) fun _ hq ↦ absurd hq List.not_mem_nil
      let g3 := ghosts m0 recFrame []
      refine ck_walk (s0 := s2) (rs := []) (g := g3) H hS hAr hpl c1 (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSr (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
        (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil hl3.2.2 (fun q hq ↦ ?_) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨rfl, trivial⟩ hr3 ⟨fun s4 hl4 hr4 _ ↦ ?_, trivial⟩
      · rw [List.mem_singleton.mp hq]
        exact sp c1 rfl
      refine .done _ (stop _ (rec_lib (fails := (· = 0)) site_sums rfl hr1 hl.2.2.1 hl.2.2.2 hr12 hpc2 hsp2 h9 hr4 (.inl ⟨hl4.2.2.1, ?_, hrf (by rw [← hp]; exact h9)⟩)))
      rw [show reg s4.data .rdi = _ from hl4.1.regs .rdi (.lit 8) rfl]
      exact (show BitVec.ofNat 64 8 ≠ 0 by decide)
    all_goals
      have e0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = false := hl3.2.1.2.1
      rw [andW] at e0
      have hp0 : p ≠ 0 := fun h ↦ absurd ((ProverAsm.Whir.Rec.Weights.is_eq e0).mp h) Bool.false_ne_true
      obtain ⟨-, hal, rfl⟩ := hax.resolve_left hp0
    · have e : CmpOp.apply .ult .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 2) = true := hl3.2.1.1
      rw [ult_nat (by omega) (by decide), decide_eq_true_eq] at e
      obtain rfl : N = 1 := by omega
      obtain ⟨c1, c2, -⟩ := K3 (o := 8) (f' := recFrame) [(0, 472, 480)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; exact ⟨rfl, by show 480 + 40 ≤ recFrame; decide⟩)
      have b3 : BdStay m0 recFrame ps [(464, 472)] own st.data.dmem s3.data.dmem := (b2.trans ((out0 c2).weaken (fun _ hb ↦ List.mem_cons_of_mem _ hb) (by decide) : BdStay m0 recFrame ps [(464, 472)] own _ _)).weaken (fun _ h ↦ h) (by decide)
      have w464 : FrWord m0 464 1 s3.data := WW (o := 464) (v := .var 18) hl3 rfl (by decide +kernel) rfl
      refine go (k' := 480) hp0 hal c1 b3 (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) w464 ((hl3.1.regs .r12 (.var 18) rfl).trans rfl) ((hl3.1.regs .r13 (.reg .r13) rfl).trans q13) (.inl ⟨rfl, rfl, (hl3.1.regs .rbx (.var 20) rfl).trans rfl⟩) hl3.2.2 (hr2.trans hr3)
    · have e : CmpOp.apply .ult .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 2) = false := hl3.2.1.1
      rw [ult_nat (by omega) (by decide), decide_eq_false_iff_not] at e
      obtain ⟨c1, c2, -⟩ := K3 (o := 0) (f' := recFrame + 8) [(0, 0, 8), (0, 472, 480)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨rfl, by show 8 + 40 ≤ recFrame; decide⟩
        · exact ⟨rfl, by show 480 + 40 ≤ recFrame; decide⟩)
      have b3 : BdStay m0 recFrame ps [(464, 472)] own st.data.dmem s3.data.dmem := (b2.trans ((out0 c2).weaken (fun _ hb ↦ List.mem_cons_of_mem _ hb) (by decide) : BdStay m0 recFrame ps [(464, 472)] own _ _)).weaken (fun _ h ↦ h) (by decide)
      have w464 : FrWord m0 464 N s3.data := WW (o := 464) (v := .var 18) hl3 rfl (by decide +kernel) (nat64 (by omega))
      have em : BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * N)) (BitVec.ofNat 64 18446744073709551592) = BitVec.ofNat 64 (24 * (N - 1)) := by
        rw [add_nat]
        refine BitVec.eq_of_toNat_eq ?_
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hl4 := block_lent (Sr := Sr) H c1 (by decide) hSr (b := (p, 24 * N)) List.mem_cons_self (o := 0) (k := 24 * (N - 1)) (by show 0 + 24 * (N - 1) ≤ 24 * N; omega)
      have hsp := spot_block (Sr := Sr) (F := recFrame) (old := []) H hAr c1 (by decide) hSr (fun _ h ↦ absurd h List.not_mem_nil) (b := (p, 24 * N)) List.mem_cons_self (fun h ↦ absurd h List.not_mem_nil) (o := 0) (k := 24 * (N - 1))
        (by show 0 + 24 * (N - 1) ≤ 24 * N; omega)
      rw [show off ((p, 24 * N) : BitVec 64 × Nat).1 0 = p from BitVec.add_zero p] at hl4 hsp
      obtain ⟨hw4, hD⟩ := hl4 _ List.mem_cons_self
      have hnd := own_nodup c1
      refine fill_step H c1 (by decide) (by decide) hSr (D := p) (n := 24 * (N - 1)) (hl3.1.regs .rdi (.var 20) rfl) ?_ (by omega) hw4 hD (hr2.trans hr3) hset hl3.2.2.1 (hl3.1.regs .rsi (.lit 0) rfl) fun s4 hpc4 ck4 hsv4 hz hso hr4 ↦ ?_
      · rw [show reg s3.data .rdx = _ from (hl3.1.regs .rdx (.bin .add .W64 (.var 21) (.lit 18446744073709551592)) rfl).trans em, nat64 (by omega)]
      have b4 : BdStay m0 recFrame ps [] own s3.data.dmem s4.data.dmem :=
        ⟨fr_out H c1 hSr hso hAr hsp.fr, own_out H c1 hSr hso (fun _ hc ↦ List.mem_cons_of_mem _ hc) fun c hc q hq hq' ↦ (List.nodup_cons.mp hnd).1 (own_eq c1 List.mem_cons_self (List.mem_cons_of_mem _ hc) (Nat.lt_of_lt_of_le hq' (by show _ ≤ 24 * N; omega)) hq ▸ hc),
          ps_out H c1 hSr hso hsp.ps⟩
      refine go (k' := 440) hp0 hal ck4 ((b3.trans b4).weaken (fun _ h ↦ h) (by decide)) hz (b4.frame.word rfl (by decide) w464) ((hsv4 .r12 rfl).trans (hl3.1.regs .r12 (.var 18) rfl)) ((hsv4 .r13 rfl).trans ((hl3.1.regs .r13 (.reg .r13) rfl).trans q13))
        (.inr ⟨rfl, (hsv4 .rbx rfl).trans (hl3.1.regs .rbx (.var 20) rfl), (hsv4 .r15 rfl).trans (hl3.1.regs .r15 (.var 21) rfl)⟩) (hpc4.trans hl3.2.2.2) hr4
  · exfalso
    have e : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 384307168202282325) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 384307168202282325)) = false := hl.2.1.1
    rw [ult_nat (by omega) (by decide), eq_nat (by omega) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at e
    omega

end

end

#guard_axioms sum_start

end ProverAsm.Whir.Rec.Zero
