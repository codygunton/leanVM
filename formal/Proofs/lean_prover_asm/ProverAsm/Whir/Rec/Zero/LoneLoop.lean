module

public import ProverAsm.Whir.Rec.Zero.LoneTask
public import ProverAsm.Whir.Rec.Zero.LoneWalks
import all ProverAsm.Whir.Rec.Zero.LoneWalks
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The projection on the body's own thread (x86-64)

`LoopAt`: the loop's head (390): the first `i` tasks have their rows in the output, and the rows' blocks are the body's. `turn_call`, `turn_store`: one turn. `lone_tasks`: **all tasks**, from 382 to the job's end (406), or to a refused
allocation of the closure.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt SiteRo Bd BdStay Seen ghosts frameReg frame_slot bd_walk LimBd own_live own_eq own_nodup)
open ProverAsm.Commit.X64.Keep (add_nat eq_nat)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks with the output's left out. -/
def noBuf (own : List (BitVec 64 × Nat)) (b : BitVec 64 × Nat) : List (BitVec 64 × Nat) := own.filter (· ≠ b)

/-- **After `i` tasks**, from the state `d1` at the loop's start: what the body holds and what it has left as it was; the rows. -/
structure TasksAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (buf : BitVec 64) (own : List (BitVec 64 × Nat)) (d1 : DataMem)
    (pn : Nat → BitVec 64) (i : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (L : List (Nat × Nat)) (m : MachineData) : Prop where
  bd : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ' lines' ((projLay a m0 T buf).blocks pn 0 i ++ own) m
  stay : BdStay m0 recFrame a.ps L (noBuf own (buf, 24 * (a.nLanes * partsA T a))) d1 m.dmem
  rows : ∀ u < i, RowAt m.dmem ((projLay a m0 T buf).outA u) (pn u) ((projLay a m0 T buf).row u)
  r13 : reg m .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a)

/-- **The loop's head** (390), before task `i`. -/
structure LoopAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (buf : BitVec 64) (own : List (BitVec 64 × Nat)) (d1 : DataMem)
    (pn : Nat → BitVec 64) (i : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (m : MachineData) : Prop extends TasksAt rt S σ T pool wp tb cell sc a m0 buf own d1 pn i σ' lines' [(2176, 2200)] m where
  rbx : reg m .rbx = BitVec.ofNat 64 i
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * i)
  r14 : reg m .r14 = fr m0 1680
  r15 : reg m .r15 = fr m0 2176

/-- What the loop needs of its surroundings: the call's entry, the code of the closure, the library's contracts, the job's memory at the loop's start `d1`, and the blocks that are followed. -/
structure LoneEnv [Host] (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (buf : BitVec 64) (own : List (BitVec 64 × Nat)) (d1 : MachineData)
    (k kp kf kd ka : Nat) (vt : Label) (entry : Int64) : Prop where
  pre : RecEntry rt S σ T pool wp tb cell sc a W m0
  img : RecImage S σ T pool wp tb cell sc a m0
  tbs : sc.tbs 0 = tb
  shape : RecShape a
  placed : Placed recCode k
  proj : ProjPlaced kp kf kd ka
  lib : LoneLib rt tb
  hole : HoleOff rt
  ro : SiteRo S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 vt entry
  stack : Sr + (recFrame + 8) ≤ S
  budget : rt.budget + 1904 + 11984 ≤ Sr
  mem : ProjMem a m0 T buf d1
  keep : ∀ b ∈ stayBlocks a m0.dmem, b ∈ own
  out : (buf, 24 * (a.nLanes * partsA T a)) ∈ own
  apart : (buf, 24 * (a.nLanes * partsA T a)) ∉ stayBlocks a m0.dmem
  small : a.nLanes * partsA T a < 2 ^ 58

end

public section

/-- A pointer into the frame, 8 bytes into its region. -/
theorem fr_ptr [Host] {m0 : MachineData} {A : Cut2} {g : Nat → BitVec 64} {k : Nat} {d : MachineData} (h0 : (A.regions g)[0]? = some (frameReg m0 recFrame 8)) (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d) = fr m0 o := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [h0, BitVec.ofInt_natCast]
  exact frame_slot o

theorem blocks_same (y : Lay) {pn pn' : Nat → BitVec 64} {s : Nat} : ∀ n, (∀ u < n, pn' (s + u) = pn (s + u)) → y.blocks pn' s n = y.blocks pn s n
  | 0, _ => rfl
  | n + 1, h => by rw [Lay.blocks, Lay.blocks, h n (Nat.lt_succ_self n), blocks_same y n fun u hu ↦ h u (Nat.lt_succ_of_lt hu)]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {buf : BitVec 64}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {d1 : MachineData} {k kp kf kd ka i : Nat} {vt : Label} {entry : Int64} {s0 st : MachineState} {pn : Nat → BitVec 64} {R : MachineState → Prop}

theorem LoneEnv.stay (E : LoneEnv rt S Sr σ T pool wp tb cell sc a W m0 buf own d1 k kp kf kd ka vt entry) : ∀ b ∈ stayBlocks a m0.dmem, b ∈ noBuf own (buf, 24 * (a.nLanes * partsA T a)) := fun b hb ↦
  List.mem_filter.mpr ⟨E.keep b hb, decide_eq_true fun e ↦ E.apart (e ▸ hb)⟩

/-- **To the closure's call** for task `i`. -/
theorem turn_call (E : LoneEnv rt S Sr σ T pool wp tb cell sc a W m0 buf own d1 k kp kf kd ka vt entry) (h : LoopAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem pn i σ' lines' st.data) (hpc : st.pc = Host.addrOf (k + 390))
    (hr : Reaches s0 st) (cont : ∀ c, Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 (recFrame + 8) σ' lines' ((projLay a m0 T buf).blocks pn 0 i ++ own) c.data →
      BdStay m0 recFrame a.ps [] ((projLay a m0 T buf).blocks pn 0 i ++ own) st.data.dmem c.data.dmem → reg c.data .rdi = fr m0 2176 → reg c.data .rsi = fr m0 1168 → reg c.data .rdx = BitVec.ofNat 64 i →
      reg c.data .rbp = buf → (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg c.data r = reg st.data r) → c.pc = Host.addrOf kp → retOf c.data = Host.addrOf (k + 398) → Reaches s0 c → Eventually (step1 Host.exe) R c) :
    Eventually (step1 Host.exe) R st := by
  have H := home_of E.pre E.img E.tbs
  have hAr := args_of E.pre E.img
  have hS : recFrame + 8 ≤ S := by have := E.stack; omega
  have hM := E.mem.stay E.pre E.img E.tbs h.stay (by decide) E.stay h.bd
  let g := ghosts m0 recFrame [BitVec.ofNat 64 (a.nLanes * partsA T a), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), buf]
  have h0 : (atLa.regions g)[0]? = some (frameReg m0 recFrame 8) := rfl
  have P := fun o ↦ fr_ptr (k := k) (d := st.data) h0 o
  refine bd_walk (rs := []) (g := g) H hS hAr E.placed h.bd (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wLa (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl (fun _ hx ↦ absurd hx List.not_mem_nil) .nil hpc
    ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun c hl hr' K ↦ ?_, trivial⟩
  · intro p hp
    simp only [atLa, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show rspOf st.data = _ from h.bd.kept.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (P 0).symm)
    · exact h.r13
    · exact h.rbx
    · exact h.r12
    · exact h.r14.trans (P 1680).symm
    · exact h.r15.trans (P 2176).symm
  · have w : ∀ {o v : Nat} {s : Sym}, FrWord m0 o v st.data → (s.eval (atLa.envAt k g st.data)).toNat = v → WordAt st.data.dmem ((atLa.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (s.eval (atLa.envAt k g st.data)).toNat := fun hw e ↦ by
      rw [e]; exact ProverAsm.Whir.Open.fr_word (n := 8) hw
    intro p hp
    simp only [atLa, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact w (hM.chain.2.1 0 (Nat.succ_pos 1)) (congrArg BitVec.toNat (P 400))
    · exact w (hM.chain.2.1 1 (Nat.lt_succ_self 1)) (congrArg BitVec.toNat (P 1168))
    · exact w hM.chain.1 rfl
  · obtain ⟨b1, b2, -⟩ := K (o := 0) (f' := recFrame + 8) [(0, 0, 8)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)
    have hq : c.pc = Kraken.label! _ ∧ retOf c.data = Host.addrOf (k + 398) := hl.2.2
    refine cont c b1 (b2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨hb, by simp⟩) (by decide)) ((hl.1.regs .rdi _ rfl).trans (P 2176)) ((hl.1.regs .rsi _ rfl).trans (P 1168)) (hl.1.regs .rdx _ rfl) (hl.1.regs .rbp _ rfl) ?_
      (hq.1.trans (E.proj.pc.label (j := 0) rfl)) hq.2 hr'
    intro r hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact (hl.1.regs .rbx _ rfl).trans h.rbx.symm
    · exact (hl.1.regs .r12 _ rfl).trans h.r12.symm
    · exact (hl.1.regs .r13 _ rfl).trans h.r13.symm
    · exact ((hl.1.regs .r14 _ rfl).trans (P 1680)).trans h.r14.symm
    · exact ((hl.1.regs .r15 _ rfl).trans (P 2176)).trans h.r15.symm

/-- **The row goes to its place** (398), after the closure's return with the row's block `p`: the next task's head, or the end. -/
theorem turn_store (E : LoneEnv rt S Sr σ T pool wp tb cell sc a W m0 buf own d1 k kp kf kd ka vt entry) {p : BitVec 64} (hi : i < a.nLanes * partsA T a)
    (bd : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ' lines' ((p, 24 * a.nTerms) :: ((projLay a m0 T buf).blocks pn 0 i ++ own)) st.data)
    (stay : BdStay m0 recFrame a.ps [(2176, 2200)] (noBuf own (buf, 24 * (a.nLanes * partsA T a))) d1.dmem st.data.dmem)
    (rows : ∀ u < i, RowAt st.data.dmem ((projLay a m0 T buf).outA u) (pn u) ((projLay a m0 T buf).row u)) (row : RowAt st.data.dmem (fr m0 2176) p ((projLay a m0 T buf).row i))
    (r13 : reg st.data .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a)) (rbx : reg st.data .rbx = BitVec.ofNat 64 i) (r12 : reg st.data .r12 = BitVec.ofNat 64 (24 * i)) (r14 : reg st.data .r14 = fr m0 1680)
    (r15 : reg st.data .r15 = fr m0 2176) (rbp : reg st.data .rbp = buf) (hpc : st.pc = Host.addrOf (k + 398)) (hr : Reaches s0 st)
    (next : ∀ st' pn', i + 1 < a.nLanes * partsA T a → LoopAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem pn' (i + 1) σ' lines' st'.data → st'.pc = Host.addrOf (k + 390) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (last : ∀ st' pn', i + 1 = a.nLanes * partsA T a → TasksAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem pn' (i + 1) σ' lines' [(2176, 2200)] st'.data → st'.pc = Host.addrOf (k + 406) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of E.pre E.img E.tbs
  have hAr := args_of E.pre E.img
  have hS : recFrame + 8 ≤ S := by have := E.stack; omega
  have hsm := E.small
  let y := projLay a m0 T buf
  have hB : (buf, 24 * (a.nLanes * partsA T a)) ∈ (p, 24 * a.nTerms) :: (y.blocks pn 0 i ++ own) := List.mem_cons_of_mem _ (List.mem_append_right _ E.out)
  have hnd := own_nodup bd.kept
  have hl := own_live bd.kept hB
  have hnw : NoWrap buf (24 * (a.nLanes * partsA T a)) := hl.2.1
  obtain ⟨w1, w2, w3, w4⟩ := row
  have hz : ((projLay a m0 T buf).row i).size = a.nTerms := row_size _ _ _ _ _
  rw [hz] at w1 w3 w4
  have hzl : a.nTerms < 2 ^ 64 := w1.2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _
  let g := ghosts m0 recFrame [BitVec.ofNat 64 (a.nLanes * partsA T a), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), buf, y.outA i, BitVec.ofNat 64 a.nTerms, p, BitVec.ofNat 64 a.nTerms]
  have h0 : (atLb.regions g)[0]? = some (frameReg m0 recFrame 8) := rfl
  have h1 : (atLb.regions g)[1]? = some (y.outA i, 24) := rfl
  have P := fun o ↦ fr_ptr (k := k) (d := st.data) h0 o
  have hio : 24 * i + 24 ≤ 24 * (a.nLanes * partsA T a) := by omega
  have seen : Seen S m0 8 st.data.dmem (y.outA i, 24) := bd.seen H hAr hB (o := 24 * i) (n := 24) hio (by decide)
  refine bd_walk (rs := [(y.outA i, 24)]) (g := g) H hS hAr E.placed bd (by decide) [(buf, 24 * (a.nLanes * partsA T a))] (fun b hb ↦ List.mem_singleton.mp hb ▸ hB) wLb (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ seen) (List.pairwise_singleton _ _) hpc ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ?_ ⟨trivial, trivial, trivial⟩ hr ?_
  · intro q hq
    simp only [atLb, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show rspOf st.data = _ from bd.kept.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (P 0).symm)
    · exact r13
    · exact rbx
    · exact r12
    · exact r14.trans (P 1680).symm
    · exact r15.trans (P 2176).symm
    · exact rbp
  · have w : ∀ {o v : Nat} {s : Sym}, FrWord m0 o v st.data → (s.eval (atLb.envAt k g st.data)).toNat = v → WordAt st.data.dmem ((atLb.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (s.eval (atLb.envAt k g st.data)).toNat := fun hw e ↦ by
      rw [e]; exact ProverAsm.Whir.Open.fr_word (n := 8) hw
    intro q hq
    simp only [atLb, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine w (v := a.nTerms) (o := 2176) ?_ (ProverAsm.Whir.Rec.Commit.nat64 hzl)
      rw [show fr m0 2176 + BitVec.ofNat 64 0 = fr m0 2176 from BitVec.add_zero _] at w1
      exact w1
    · refine w (v := p.toNat) (o := 2184) ?_ rfl
      show WordAt _ (fr m0 2184) 8 _
      rw [show fr m0 2184 = fr m0 2176 + BitVec.ofNat 64 8 from fr_off 2176 8]
      exact w2
    · refine w (v := a.nTerms) (o := 2192) ?_ (ProverAsm.Whir.Rec.Commit.nat64 hzl)
      show WordAt _ (fr m0 2192) 8 _
      rw [show fr m0 2192 = fr m0 2176 + BitVec.ofNat 64 16 from fr_off 2176 16]
      exact w3
  · intro q hq
    simp only [atLb, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show BinOp.apply .add .W64 buf (BitVec.ofNat 64 (24 * i)) = y.outA i + BitVec.ofInt 64 0
    rw [ProverAsm.Whir.Open.addW]
    exact (BitVec.add_zero _).symm
  -- What both leaves have.
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atLb.envAt k g st.data) k st' → (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = recFrame + 8 → writesWithin lf.S lim = true → LimBd recFrame atLb g tb [(buf, 24 * (a.nLanes * partsA T a))] lim →
        Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 f' σ' lines' ((p, 24 * a.nTerms) :: (y.blocks pn 0 i ++ own)) st'.data ∧ BdStay m0 recFrame a.ps (frOf lim) (((p, 24 * a.nTerms) :: (y.blocks pn 0 i ++ own)).filter (· ∉ [(buf, 24 * (a.nLanes * partsA T a))])) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atLb.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [(1, 0, 24)] = true ∧ hasWord atLb lf.S 1 0 (.var 23) = true ∧ hasWord atLb lf.S 1 8 (.var 24) = true ∧ hasWord atLb lf.S 1 16 (.var 25) = true ∧ lf.S.reg .r13 = some (.var 18)) →
      TasksAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem (fun u ↦ if u = i then p else pn u) (i + 1) σ' lines' [(2176, 2200)] st'.data := by
    intro lf st' hl K ⟨x1, x2, x3, x4, x5, x6⟩
    obtain ⟨b1, b2, b3⟩ := K (o := 8) (f' := recFrame) [(1, 0, 24)] x1 (by omega) x2 fun q hq ↦ .inr (by
      rw [List.mem_singleton.mp hq]
      refine ⟨by decide, fun b n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
      exact ⟨Nat.le_refl _, .inr ⟨_, List.mem_singleton_self _, fun q hq ↦ range_part (o := 24 * i) hio hq⟩⟩)
    have b3 : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (y.outA i) 24 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq' ↦ b3 q hq fun p hp _ b n hb ↦ by
      rw [List.mem_singleton.mp hp] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
      exact hq'
    have hnb : ∀ b ∈ (p, 24 * a.nTerms) :: y.blocks pn 0 i, b ≠ (buf, 24 * (a.nLanes * partsA T a)) := fun b hb e ↦ by
      have h := hnd
      rw [← List.cons_append] at h
      exact (List.nodup_append.mp h).2.2 b hb _ E.out e
    have same : ∀ b ∈ (p, 24 * a.nTerms) :: y.blocks pn 0 i, ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun b hb q hq ↦
      b2.own b (List.mem_filter.mpr ⟨by rw [← List.cons_append]; exact List.mem_append_left _ hb, by simpa using hnb b hb⟩) q hq
    have eb : y.blocks (fun u ↦ if u = i then p else pn u) 0 (i + 1) = (p, 24 * a.nTerms) :: y.blocks pn 0 i := by
      rw [Lay.blocks]
      simp only [Nat.zero_add, ite_eq_left]
      rw [blocks_same y i fun u hu ↦ by simp only [Nat.zero_add]; exact ite_eq_right (by omega)]
      rfl
    refine ⟨by rw [eb]; exact b1, (stay.trans (b2.weaken (L' := []) (fun b hb ↦ ?_) (by decide))).weaken (fun _ h ↦ h) (by decide), fun u hu ↦ ?_, hl.1.regs .r13 _ x6⟩
    · obtain ⟨h2, h3⟩ := List.mem_filter.mp hb
      exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _ h2), by simpa using h3⟩
    · by_cases e : u = i
      · subst e
        simp only [ite_eq_left]
        have W : ∀ {o : Nat} {s : Sym}, hasWord atLb lf.S 1 o s = true → WordAt st'.data.dmem (y.outA u + BitVec.ofNat 64 o) 8 (s.eval (atLb.envAt k g st.data)).toNat := fun h ↦ leaf_word hl.1 h h1
        refine ⟨?_, W x4, ?_, fun j hj ↦ ?_⟩
        · rw [hz, ← ProverAsm.Whir.Rec.Commit.nat64 hzl]; exact W x3
        · rw [hz, ← ProverAsm.Whir.Rec.Commit.nat64 hzl]; exact W x5
        · rw [hz] at hj
          exact (same _ List.mem_cons_self _ (inRange_lt' hj)).trans (w4 j hj)
      · have hu : u < i := by omega
        simp only [ite_eq_right e]
        refine rowAt_keep (rows u hu) (fun q hq ↦ ?_) fun q hq ↦ ?_
        · have hq1 : InRange buf (24 * (a.nLanes * partsA T a)) q := range_part (o := 24 * u) (k := 24) (by omega) hq
          refine b3 q (bd.kept.own_stk H hB hq1) fun hq2 ↦ ?_
          have o1 : ∀ v, v < (a.nLanes * partsA T a) → (y.outA v).toNat = buf.toNat + 24 * v := fun v hv ↦ by
            have h := hnw
            unfold NoWrap at h
            exact toNat_add_ofNat buf (24 * v) (by omega)
          unfold NoWrap at hnw
          rw [inRange_iff (by rw [o1 _ (by omega)]; omega), o1 _ (by omega)] at hq hq2
          omega
        · refine same (pn u, 24 * y.nT) (List.mem_cons_of_mem _ ((blocks_perm y pn 0 i).mem_iff.mpr (List.mem_map.mpr ⟨u, List.mem_range'_1.mpr (by omega), rfl⟩))) q ?_
          rwa [show (y.row u).size = y.nT from row_size _ _ _ _ _] at hq
  have cond : (SBool.cmp .eq .W64 (.var 18) (.bin .add .W64 (.var 19) (.lit 1))).eval (atLb.envAt k g st.data) = decide ((a.nLanes * partsA T a) = i + 1) := by
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 (a.nLanes * partsA T a)) (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) = _
    rw [add_nat, eq_nat (by omega) (by omega)]
  refine ⟨fun st' hl hr' K ↦ ?_, fun st' hl hr' K ↦ ?_, trivial⟩
  · have hc : (!(SBool.cmp .eq .W64 (.var 18) (.bin .add .W64 (.var 19) (.lit 1))).eval (atLb.envAt k g st.data)) = true := hl.2.1.1
    rw [cond, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine next st' _ (by omega) ⟨key hl K (by decide +kernel), (hl.1.regs .rbx _ rfl).trans ?_, (hl.1.regs .r12 _ rfl).trans ?_, (hl.1.regs .r14 _ rfl).trans (P 1680), (hl.1.regs .r15 _ rfl).trans (P 2176)⟩ hl.2.2 hr'
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = _
      rw [add_nat]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * i)) = _
      rw [add_nat]
      congr 1
      omega
  · have hc : (!(SBool.cmp .eq .W64 (.var 18) (.bin .add .W64 (.var 19) (.lit 1))).eval (atLb.envAt k g st.data)) = false := hl.2.1.1
    rw [cond, Bool.not_eq_false', decide_eq_true_eq] at hc
    exact last st' _ hc.symm (key hl K (by decide +kernel)) hl.2.2 hr'

/-- **All tasks**, from the loop's head before task `i`. -/
theorem lone_loop (E : LoneEnv rt S Sr σ T pool wp tb cell sc a W m0 buf own d1 k kp kf kd ka vt entry) (stop : ∀ e, ClaimNull (projCalls kp) e → Reaches s0 e → R e)
    (cont : ∀ st' pn' σ2, TasksAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem pn' (a.nLanes * partsA T a) σ2 lines' [(2176, 2200)] st'.data → st'.pc = Host.addrOf (k + 406) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (r i : Nat) (pn : Nat → BitVec 64) (σ' : RtState) (st : MachineState), i + r + 1 = a.nLanes * partsA T a → LoopAt rt S σ T pool wp tb cell sc a m0 buf own d1.dmem pn i σ' lines' st.data → st.pc = Host.addrOf (k + 390) → Reaches s0 st →
      Eventually (step1 Host.exe) R st := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro i pn σ' st hi h hpc hr
  have hlt : i < a.nLanes * partsA T a := by omega
  refine turn_call E h hpc hr fun c b1 b2 rdi rsi rdx rbp rg pc ret hr1 ↦ ?_
  have hns : ∀ b ∈ noBuf own (buf, 24 * (a.nLanes * partsA T a)), b ∈ (projLay a m0 T buf).blocks pn 0 i ++ own := fun b hb ↦ List.mem_append_right _ (List.mem_filter.mp hb).1
  have s1 : BdStay m0 recFrame a.ps [(2176, 2200)] (noBuf own (buf, 24 * (a.nLanes * partsA T a))) d1.dmem c.data.dmem := (h.stay.trans (b2.weaken (L' := []) hns (by decide))).weaken (fun _ h ↦ h) (by decide)
  have hM := E.mem.stay E.pre E.img E.tbs s1 (by decide) E.stay b1
  refine (eventually_reaches (task_call E.pre E.img E.tbs E.shape E.proj E.lib E.hole E.ro E.stack E.budget b1 hM (fun b hb ↦ List.mem_append_right _ (E.keep b hb)) hlt rdi rsi rdx pc)).bind fun e ⟨hx, hr2⟩ ↦ ?_
  rcases hx with hx | ⟨σ2, p, pe, cs, b3, s3, row⟩
  · exact .done _ (stop e hx (hr1.trans hr2))
  have s4 : BdStay m0 recFrame a.ps [(2176, 2200)] (noBuf own (buf, 24 * (a.nLanes * partsA T a))) d1.dmem e.data.dmem := (s1.trans (s3.weaken hns (L' := [(2176, 2200)]) (by decide))).weaken (fun _ h ↦ h) (by decide)
  have same := b2.own.trans s3.own
  have keep : ∀ {r : Reg64}, r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] → calleeSaved r = true → reg e.data r = reg st.data r := fun h1 h2 ↦ (cs _ h2).trans (rg _ h1)
  refine turn_store E hlt b3 s4 (fun u hu ↦ ?_) row ((keep (by simp) rfl).trans h.r13) ((keep (by simp) rfl).trans h.rbx) ((keep (by simp) rfl).trans h.r12) ((keep (by simp) rfl).trans h.r14) ((keep (by simp) rfl).trans h.r15)
    ((cs _ rfl).trans rbp) (pe.trans ret) (hr1.trans hr2) (fun st' pn' h1 h2 h3 h4 ↦ ih (r - 1) (by omega) (i + 1) pn' σ2 st' (by omega) h2 h3 h4) fun st' pn' h1 h2 h3 h4 ↦ cont st' pn' σ2 (h1 ▸ h2) h3 h4
  have hnw : NoWrap buf (24 * (a.nLanes * partsA T a)) := (own_live h.bd.kept (List.mem_append_right _ E.out)).2.1
  refine rowAt_keep (h.rows u hu) (fun q hq ↦ same _ (List.mem_append_right _ E.out) q (range_part (o := 24 * u) (k := 24) (by omega) hq)) fun q hq ↦ ?_
  refine same (pn u, 24 * (projLay a m0 T buf).nT) (List.mem_append_left _ ((blocks_perm _ pn 0 i).mem_iff.mpr (List.mem_map.mpr ⟨u, List.mem_range'_1.mpr (by omega), rfl⟩))) q ?_
  rwa [show ((projLay a m0 T buf).row u).size = (projLay a m0 T buf).nT from row_size _ _ _ _ _] at hq

/-- **The code's own loop** (382), for at least one task, from a state where the body holds `own`. -/
theorem lone_tasks (E : LoneEnv rt S Sr σ T pool wp tb cell sc a W m0 buf own st.data k kp kf kd ka vt entry) (hn : 0 < a.nLanes * partsA T a)
    (bd : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ' lines' own st.data) (r13 : reg st.data .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a)) (hpc : st.pc = Host.addrOf (k + 382)) (hr : Reaches s0 st)
    (stop : ∀ e, ClaimNull (projCalls kp) e → Reaches s0 e → R e)
    (cont : ∀ st' pn' σ2, TasksAt rt S σ T pool wp tb cell sc a m0 buf own st.data.dmem pn' (a.nLanes * partsA T a) σ2 lines' [(2176, 2200)] st'.data → st'.pc = Host.addrOf (k + 406) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of E.pre E.img E.tbs
  have hAr := args_of E.pre E.img
  have hS : recFrame + 8 ≤ S := by have := E.stack; omega
  have hsm := E.small
  let g := ghosts m0 recFrame [BitVec.ofNat 64 (a.nLanes * partsA T a)]
  have h0 : (atLz.regions g)[0]? = some (frameReg m0 recFrame 8) := rfl
  have P := fun o ↦ fr_ptr (k := k) (d := st.data) h0 o
  have cond : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval (atLz.envAt k g st.data) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (a.nLanes * partsA T a)) (BitVec.ofNat 64 (a.nLanes * partsA T a))) (BitVec.ofNat 64 0) = _
    rw [ProverAsm.Whir.Open.andW, eq_nat (by omega) (by omega)]
    exact decide_eq_false (by omega)
  refine bd_walk (rs := []) (g := g) H hS hAr E.placed bd (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wLz (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl (fun _ hx ↦ absurd hx List.not_mem_nil) .nil hpc
    ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, trivial⟩
  · intro p hp
    simp only [atLz, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (show rspOf st.data = _ from bd.kept.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (P 0).symm)
    · exact r13
  · intro p hp
    simp only [atLz, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show WordAt st.data.dmem _ 8 ((Sym.ptr 0 ((1680 + 8 : Nat) : Int)).eval (atLz.envAt k g st.data)).toNat
    rw [P 1680]
    exact ProverAsm.Whir.Open.fr_word (n := 8) E.mem.chain.2.2
  · have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval (atLz.envAt k g st.data) = true := hl.2.1.1
    rw [cond] at hc
    cases hc
  · obtain ⟨b1, b2, -⟩ := K (o := 8) (f' := recFrame) [] rfl (by omega) (by decide +kernel) fun p hp ↦ absurd hp List.not_mem_nil
    refine lone_loop E stop cont (a.nLanes * partsA T a - 1) 0 (fun _ ↦ 0) σ' c (by omega) ⟨⟨b1, b2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨(List.mem_filter.mp hb).1, by simp⟩) (by decide), fun u hu ↦ absurd hu (Nat.not_lt_zero _), hl.1.regs .r13 _ rfl⟩,
      hl.1.regs .rbx _ rfl, hl.1.regs .r12 _ rfl, (hl.1.regs .r14 _ rfl).trans (P 1680), (hl.1.regs .r15 _ rfl).trans (P 2176)⟩ hl.2.2 hr'

end

#guard_axioms lone_tasks

end

end ProverAsm.Whir.Rec.Zero
