module

public import ProverX64V3Clmul.Whir.EvalSk.Passes
import all ProverX64V3Clmul.Whir.EvalSk.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
public import ProverX64V3Clmul.Execute.LibSpecs
import ProverAsm.Commit.X64.Keep.Post
import ProverAsm.Heavy

/-!
# `eval_sk_at_vks` meets its contract

- `s0`, `s13`, `s19`, `s24`, `s29`: the two blocks and `memset`, or a refused `malloc`. `s36`, `s200`: the returns.
- `sk_spec`: a run returns with the values, or one of its `malloc`s was refused.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks (code entryLabel)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement (TablesAt TableAt tableRegions)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut (RefusedExit)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-- The call at `m`. -/
def fx [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) : Fx := Fx.of rt σ m S 64 ["malloc", "free", "memset"] (tableRegions tables) [(reg m .rdi, 24)]

/-- **The function returned at `st'`**, with the values in the block at `v.sp`. -/
structure Fin [Host] (x : Fx) (v : Cx) (st' : MachineState) : Prop where
  pc : st'.pc = retOf x.m0
  rsp : rspOf st'.data = rspOf x.m0 + 8#64
  saved : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r
  hp : Hp x [v.sb] st'.data
  out : SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q)
  w0 : WordAt st'.data.dmem (v.r + BitVec.ofNat 64 0) 8 (v.n + 1)
  w1 : WordAt st'.data.dmem (v.r + BitVec.ofNat 64 8) 8 v.sp.toNat
  w2 : WordAt st'.data.dmem (v.r + BitVec.ofNat 64 16) 8 (v.n + 1)
  has : Has (v.n + 1) sk v.sp st'.data
  al8 : v.sp.toNat % 8 = 0

/-- The run from `st` ended at a refused `malloc`, whose return address is directive `i`. -/
def Refused [Host] (k i : Nat) (st st' : MachineState) : Prop := VecExit st' ∧ AnsweredVia st "malloc" (Host.addrOf (k + i)) (· = 0) (fun _ _ ↦ True) st'

end

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem nv_toNat [Kraken.Labels] {E : Env} {a : Sym} {m : Nat} (h : a.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : (a.eval E).toNat = m := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

/-! ## The returns -/

/-- **The return after the passes.** -/
theorem s200 (hp : Placed code k) (hv : Ok' x v) {Sf : Nat} (hfree : FreeSpec x.rt Sf) (hSf : Sf ≤ x.S) (h : HAt x k c200 v.two (B2 x v (v.n + 1)) g st) :
    Eventually (step1 Host.exe) (Fin x v) st := by
  have f := h.p
  have hn := hv.n
  refine h.at2.walk hp w200 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  have hkk : ∀ y, y ∈ [v.sb] ↔ y ∈ v.two ∧ y ≠ v.lb := fun y ↦ by
    have := f.ne
    simp only [Cx.two, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; exact ⟨.inr rfl, this⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
  refine (h.tailFree hv.ok hl.1 hl.2.2 hfree hSf (lb_mem v) ((hl.1.regs .rdi _ r200).trans f.g20) hkk (lim := [(13, 0, 24)]) (hv.F.symm ▸ e200)).mono fun st2 ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_
  have hg5 : g 5 = v.r := f.g5
  have e1 : (n1.eval (c200.envAt k g st.data)).toNat = v.n + 1 := nv_toNat (nv_add (gv f.g4) (nv_lit 1)) (by omega)
  have e24 : ((Sym.var 19).eval (c200.envAt k g st.data)).toNat = v.sp.toNat := congrArg BitVec.toNat f.g19
  have w0 := HAt.wroteW hl.1 (r := 13) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f200a
  have w1 := HAt.wroteW hl.1 (r := 13) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f200b
  have w2 := HAt.wroteW hl.1 (r := 13) (o := 16) (sz := 24) (b := g 5) rfl (by decide) f200c
  rw [e1, hg5] at w0 w2
  rw [e24, hg5] at w1
  have tr : ∀ {o n : Nat}, o + 8 ≤ 24 → WordAt st1.data.dmem (v.r + BitVec.ofNat 64 o) 8 n → WordAt st2.data.dmem (v.r + BitVec.ofNat 64 o) 8 n := fun {o n} ho hw ↦ by
    have e : ∀ i < 8, st2.data.dmem.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = st1.data.dmem.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
      h6 _ (.inr (.inl (by rw [shift_add]; exact hv.r.2.2 _ (by omega)))) id
    exact ⟨fun i hi ↦ by rw [e i hi]; exact hw.1 i hi, (ProverAsm.Runtime.wordOf_congr e).trans hw.2⟩
  exact { pc := h1, rsp := h2, saved := h3, hp := h4, out := h7, w0 := tr (by decide) w0, w1 := tr (by decide) w1, w2 := tr (by decide) w2, al8 := f.al1
          has := Has.keep f.hasS h5 (List.mem_singleton_self _) (Nat.le_refl _) (offWr hv.ok h.hp (sb_mem v) (r := 13) rfl (hg5 ▸ hv.r) (Nat.le_refl _)) }

/-- **The return without a pass.** -/
theorem s36 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c36 [v.sb] (F36 x v) g st) : Eventually (step1 Host.exe) (Fin x v) st := by
  have f := h.p
  refine h.at2.walk hp w36 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := [(13, 0, 8), (14, 0, 24)]) hl.2.2 (hv.F.symm ▸ e36) (by decide)
  have hg5 : g 5 = v.r := f.g5
  have e1 : ((Sym.var 24).eval (c36.envAt k g st.data)).toNat = v.n + 1 := by rw [f.n0]; exact nv_toNat (gv f.g24) (by decide)
  have e2 : ((Sym.lit 1).eval (c36.envAt k g st.data)).toNat = v.n + 1 := by rw [f.n0]; rfl
  have e24 : ((Sym.var 19).eval (c36.envAt k g st.data)).toNat = v.sp.toNat := congrArg BitVec.toNat f.g19
  have w0 := HAt.wroteW hl.1 (r := 14) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f36a
  have w1 := HAt.wroteW hl.1 (r := 14) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f36b
  have w2 := HAt.wroteW hl.1 (r := 14) (o := 16) (sz := 24) (b := g 5) rfl (by decide) f36c
  have w3 := HAt.wroteW hl.1 (r := 13) (o := 0) (sz := 8) (b := g 19) rfl (by decide) f36d
  rw [e1, hg5] at w0
  rw [e2, hg5] at w2
  rw [e24, hg5] at w1
  rw [show g 19 = v.sp from f.g19] at w3
  refine { pc := h1, rsp := h2, saved := h3, hp := h4, out := h6, w0 := w0, w1 := w1, w2 := w2, al8 := f.al1, has := fun j hj ↦ ?_ }
  obtain rfl : j = 0 := by have := f.n0; omega
  rw [sk_zero]
  exact w3.2

/-! ## The blocks -/

/-- **A call of `memset`** of `n` bytes of the values' block. -/
theorem s19 (hp : Placed code k) (hv : Ok' x v) {Ss : Nat} (hset : MemsetSpec x.rt Ss) (hS : Ss + 64 ≤ x.S) (h : HAt x k c19 [v.sb] (F24 x v) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', HAt x k c24 [v.sb] (F24 x v) g' st2) st := by
  have f := h.p
  have hn := hv.n; have h0 := f.n0
  have hx := hv.ok
  have hS' : Ss + x.F ≤ x.S := by rw [hv.F]; exact hS
  have hmem : v.sb ∈ [v.sb] := List.mem_singleton_self _
  refine h.at2.walk hp w19 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hp1, hs1⟩ := h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hl.1 r19a
  obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
  have hrdi : reg st1.data .rdi = v.sp := (hl.1.regs .rdi _ r19b).trans f.g19
  have hrdx : (reg st1.data .rdx).toNat = 8 * v.n := by
    rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r19c]
    exact nv_toNat ((nv_add (nv_mul (gv f.g4) 8) (nv_lit 0)).trans (num_eq (by omega))) (by omega)
  have hin : ∀ {q}, InRange v.sp (8 * v.n) q → InRange v.sb.1 v.sb.2 q := fun hq ↦ Nat.lt_of_lt_of_le hq (by show 8 * v.n ≤ 8 * (v.n + 1); omega)
  have hnw := hp1.noWrap hmem
  have hsz := hp1.size hmem
  have hrs := hx.rsp
  have hpre : MemsetPre st1.data ∧ StackOk st1.data Ss ∧ DataRule x.rt (CopyMem Ss st1.data) st1.data := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono c1.1 (Nat.zero_le _), ?_, ?_, ?_⟩, c1.1, .of_rt c2 c1 fun q hq ↦ ?_⟩
    · rw [hrdi, hrdx]
      exact fun i hi ↦ (hp1.byte hmem (hin (inRange_lt hi))).1
    · rw [hrdi, hrdx]
      unfold NoWrap at hnw ⊢
      have : v.sb.1 = v.sp := rfl
      have : v.sb.2 = 8 * (v.n + 1) := rfl
      simp only [Cx.sb] at hnw
      omega
    · rw [hrdi, hrdx]
      refine ChunkWalk.apart_of (by omega) (by decide) fun i hi j hj e ↦ ?_
      refine (hx.base_off (hp1.byte hmem (hin (inRange_lt hi))).2).1 (.inl ((hx.low hr hS').2 ?_))
      rw [e]
      have h1 := c1.1.1; have h2 := c1.1.2.1
      unfold scratchRet
      rw [inRange_iff (by rw [ChunkWalk.toNat_sub h1]; omega), ChunkWalk.toNat_sub h1, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hrdi, hrdx] at hq
      exact (hh.blk hmem (hin hq)).2
  refine ((h.call hx hl.1 hl.2.2 (B := c24) (Stp := fun _ ↦ False) (Qc := fun m m' ↦ UpToScratch Ss MemsetPost m m' ∧ m'.df = false) (fun m hm ↦ (hset m hm).mono fun _ h ↦ .inl h) hpre rfl (σ := []) (res := []) (lim := []) (clim := [(13, 0, 8), (14, 0, 0)])
    (hv.F.symm ▸ e19) (kp := [v.sb]) (fun _ h ↦ h) h.regs (W := InRange v.sp (8 * v.n)) (fun q hq ↦ ?_) (P' := fun new' g' d ↦ new' = [v.sb] ∧ F24 x v g' d) fun d2 hq ↦ ?_)).mono fun st2 h2 ↦ ?_
  · by_cases h16 : q.toNat < v.sp.toNat + 8
    · refine .inl ⟨(13, 0, 8), List.mem_cons_self, g 19, 8, rfl, ?_, ?_⟩ <;>
      · simp only [Cx.sb] at hsz
        rw [inRange_iff (by omega)] at hq
        rw [f.g19]; simp only; omega
    · have hb := hx.base_off (h.hp.byte hmem (hin hq)).2
      refine .inr ⟨fun hf ↦ hb.1 (.inl (hx.fr hf)), hb.2, fun r b n hr0 hb' hq' ↦ ?_⟩
      simp only [Cx.sb] at hsz
      rw [inRange_iff (by omega)] at hq
      rcases h.regs.get r b n hr0 hb' with ⟨-, -, -, -, hR⟩ | ⟨hbo, -⟩
      · obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hq'
        exact hb.2 (hR i hi)
      · have hr : r = 13 ∨ r = 14 := by
          have : c19.born = [13, 14] := rfl
          rw [this] at hbo
          simpa using hbo
        rcases hr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          rw [show g 19 = v.sp from f.g19, inRange_iff (by show v.sp.toNat + 8 ≤ 2 ^ 64; omega)] at hq'
          omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          rw [show g 22 = _ from f.g22, inRange_iff (by show (at8 v.sp v.n).toNat + 8 ≤ 2 ^ 64; rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq'
          omega
  · obtain ⟨⟨⟨d, ⟨-, -, hso, hsv⟩, hsc⟩, hk⟩, hdf'⟩ := hq
    have hE : Eff x [v.sb] [v.sb] st1.data d2 (InRange v.sp (8 * v.n)) := Eff.pure hx hr hS' hp1 (fun q hq ↦ by
      rw [not_or] at hq
      refine (hsc q hq.1).trans (hso q ?_)
      rw [hrdi, hrdx]; exact hq.2) hk hsv.1 hdf' fun q hq ↦ .inr ⟨_, hmem, hin hq⟩
    have hF : F24 x v (gC [] [] [] (c19.envAt k g st.data) d2) d2 := ⟨⟨⟨f.ro, f.g4, f.g5⟩, f.g19, f.al1⟩, f.n0, f.g22⟩
    obtain ⟨g1, g2⟩ := F24.good (k := k) hv _ _ hF hE.hp
    exact ⟨[v.sb], hE, g1, g2, fun _ ↦ ⟨rfl, hF⟩⟩
  · obtain ⟨new', h2⟩ := h2.resolve_right id
    obtain ⟨rfl, hF⟩ := h2.p
    exact ⟨_, { h2 with p := hF }⟩

/-- A refused `malloc`'s exit. -/
theorem refused {c : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {st0 st1 : MachineState} {i : Nat} (h : HAt x k c new P g st) (hi : c.i = i)
    (hans : CallAnswered "malloc" st0 st (reg st.data .rax)) (hz : reg st.data .rax = 0) (hex : VecExit st1) (hr : Reaches st st1) : Refused k i st0 st1 := by
  rw [hz] at hans
  have ha := hans.answered hr
  rw [h.at2.pc, hi] at ha
  exact ⟨hex, ha⟩

theorem exit232 (hp : Placed code k) (href : Host.refuses) (h : HAt x k c232 [] (fun g _ ↦ Base x v g) g st) : Eventually (step1 Host.exe) (fun st' ↦ VecExit st' ∧ Reaches st st') st := by
  refine At2.walkReach hp h.at2 w232 ⟨rfl, trivial⟩ ⟨fun st2 hl2 hr2 ↦ .done _ ⟨⟨hl2.2.2.1, ?_, href⟩, hr2⟩, trivial⟩
  rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r232]
  show BitVec.ofNat 64 8 ≠ 0
  decide

theorem exit236 (hp : Placed code k) (href : Host.refuses) {new : List (BitVec 64 × Nat)} (h : HAt x k c236 new (fun g _ ↦ Base x v g) g st) : Eventually (step1 Host.exe) (fun st' ↦ VecExit st' ∧ Reaches st st') st := by
  refine At2.walkReach hp h.at2 w236 ⟨rfl, trivial⟩ ⟨fun st2 hl2 hr2 ↦ .done _ ⟨⟨hl2.2.2.1, ?_, href⟩, hr2⟩, trivial⟩
  rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r236]
  show BitVec.ofNat 64 8 ≠ 0
  decide

/-- **The second block**, and all after it. -/
theorem s24 (hp : Placed code k) (hv : Ok' x v) {Sm Sf : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 64 ≤ x.S) (hfree : FreeSpec x.rt Sf) (hSf : Sf ≤ x.S)
    (h : HAt x k c24 [v.sb] (F24 x v) g st) : Eventually (step1 Host.exe) (fun st' ↦ Fin x v st' ∨ Refused k 29 st st') st := by
  have f := h.p
  have hn := hv.n; have h0 := f.n0
  have hmem : v.sb ∈ [v.sb] := List.mem_singleton_self _
  refine At2.walkReach hp h.at2 w24 ⟨rfl, trivial⟩ ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * v.n := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r24b]
    exact nv_toNat ((nv_mul (gv f.g4) 8).trans (num_eq (Nat.mul_comm _ _))) (by omega)
  refine (h.mallocN hv.ok hl.1 hl.2.2 hmal (by rw [hv.F]; exact hSm) r24a r24c hrdi (by omega) rfl (σ := []) (res := [(.rax, 20)]) (lim := [(13, 0, 8), (14, 0, 8)])
      (P' := fun new' ↦ F29 x v new') (hv.F.symm ▸ e24) fun d2 new' hg hp2 hs ↦ ?_).bind fun st2 ⟨⟨new', h2⟩, h3⟩ ↦ ?_
  · have hF : F29 x v new' (gC [] [(.rax, 20)] [] (c24.envAt k g st.data) d2) d2 := ⟨⟨⟨f.ro, f.g4, f.g5⟩, f.g19, f.al1⟩, f.n0,
      hg.imp id fun ⟨a, al, b, c⟩ ↦ ⟨a, al 3 (by decide) (by omega), b, c _ hmem⟩⟩
    obtain ⟨g1, g2⟩ := F29.good (k := k) hv new' _ _ hF hp2
    exact ⟨g1, g2, hF⟩
  have hans := h3.pre hr1
  have f2 := h2.p
  generalize gC [] [(.rax, 20)] [] (c24.envAt k g st.data) st2.data = g2 at h2 f2
  have g20 : reg st2.data .rax = g2 20 := h2.at2.m.regs .rax (.var 20) rfl
  have q : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval (c29.envAt k g2 st2.data) = decide (g2 20 = 0) := by
    rw [ChunkWalk.ev_eq, decide_eq_decide]
    show BinOp.apply .and .W64 (g2 20) (g2 20) = 0#64 ↔ _
    rw [ChunkWalk.and64, BitVec.and_self]
    exact Iff.rfl
  have q1 := nv_not (nv_eq (E := c29.envAt k g2 st2.data) (gv f2.g4) (nv_lit 1) (by omega) (by decide))
  -- Both buffers.
  have key : ∀ {S : SState} {st' : MachineState}, g2 20 ≠ 0 → Match (c29.envAt k g2 st2.data) S st'.data → (∀ i < 8, findWrite 13 (0 + i) S.mem = none) →
      new' = Cx.two { v with lp := g2 20 } ∧ ∀ {g'}, AllOf (fun j ↦ g' j = g2 j) keptG → B2 x { v with lp := g2 20 } 1 g' st'.data := fun {S st'} hne hm hk ↦ by
    obtain ⟨-, hal, hnew, hne'⟩ := f2.got.resolve_left fun h ↦ hne h.1
    refine ⟨hnew, fun ⟨e4, e5, e18, e19, e20, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48, _⟩ ↦
      { ro := by rw [e18, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48]; exact f2.ro, g4 := e4.trans f2.g4, g5 := e5.trans f2.g5, g19 := e19.trans f2.g19, al1 := f2.al1, n0 := f2.n0
        g20 := e20, ne := hne', hasS := fun j hj ↦ ?_ }⟩
    obtain rfl : j = 0 := by omega
    have := (h2.known hm (w := ⟨13, 0, 8, .lit 1⟩) (by decide) rfl (b := g2 19) (sz := 8) rfl (by decide) hk).2
    rw [show g2 19 = v.sp from f2.g19] at this
    rw [sk_zero]
    exact this
  have hv2 : Ok' x { v with lp := g2 20 } := ⟨hv.ok, hv.F, hv.n, hv.r⟩
  have last : ∀ {st3 : MachineState}, AtT x k { v with lp := g2 20 } c131 (F131 x { v with lp := g2 20 }) st3 → Eventually (step1 Host.exe) (fun st' ↦ Fin x v st' ∨ Refused k 29 st st') st3 := fun ⟨g3, h3⟩ ↦
    (s131 hp hv2 h3).bind fun st4 h4 ↦ (r148 hp hv2 _ 0 st4 (Nat.le_refl _) h4).bind fun st5 ⟨g5, h5⟩ ↦ (s200 hp hv2 hfree hSf h5).mono fun _ h ↦
      .inl ⟨h.pc, h.rsp, h.saved, h.hp, h.out, h.w0, h.w1, h.w2, h.has, h.al8⟩
  refine At2.walkReach hp h2.at2 w29 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl hr ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    refine (exit236 hp (f2.got.resolve_right fun h ↦ h.1 e).2.2 (h2.to hv.ok (good236 hv _) hv.F hl e29a fun hp1 hs ↦ ⟨f2.ro, f2.g4, f2.g5⟩)).mono fun st3 ⟨h3, h4⟩ ↦ .inr ?_
    exact refused (i := 29) h2 rfl hans (g20.trans e) h3 (hr.trans h4)
  · have e := isF q hl.2.1.2.1
    have e1 := isT q1 hl.2.1.1
    obtain ⟨rfl, hB⟩ := key e hl.1 k29b
    exact (s49 hp hv2 (h2.to hv.ok (B2.good49 hv2) hv.F hl e29b fun hp1 hs ↦ hB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) (by show 2 ≤ v.n; omega)).bind fun _ h ↦ last h
  · have e := isF q hl.2.1.2.1
    have e1 := not_not.mp (isF q1 hl.2.1.1)
    obtain ⟨rfl, hB⟩ := key e hl.1 k29c
    refine last ⟨_, h2.to hv.ok (F131.good hv2) hv.F hl e29c fun hp1 hs ↦ ?_⟩
    exact { toB2 := hB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := fun j hj ↦ by
              have hj : j < v.n - 1 := hj
              omega
            g23 := by show BitVec.ofNat 64 0 = BitVec.ofNat 64 (v.n - 1); rw [e1], g30 := by show g2 20 = g2 20 + BitVec.ofNat 64 (8 * (v.n - 1)); rw [e1]; exact at8_zero _ }

/-- **From the first block on.** -/
theorem s13 (hp : Placed code k) (hv : Ok' x v) {Sm Sf Ss : Nat} (hmal : MallocSpec x.rt Sm) (hSm : Sm + 64 ≤ x.S) (hfree : FreeSpec x.rt Sf) (hSf : Sf ≤ x.S) (hset : MemsetSpec x.rt Ss)
    (hSs : Ss + 64 ≤ x.S) {new : List (BitVec 64 × Nat)} {st0 : MachineState} (h : HAt x k c13 new (F13 x v new) g st) (hans : CallAnswered "malloc" st0 st (reg st.data .rax)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ sp, Fin x { v with sp := sp } st') ∨ Refused k 13 st0 st' ∨ Refused k 29 st0 st') st := by
  have f := h.p
  have hn := hv.n
  have g19 : reg st.data .rax = g 19 := h.at2.m.regs .rax (.var 19) rfl
  have q : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).eval (c13.envAt k g st.data) = decide (g 19 = 0) := by
    rw [ChunkWalk.ev_eq, decide_eq_decide]
    show BinOp.apply .and .W64 (g 19) (g 19) = 0#64 ↔ _
    rw [ChunkWalk.and64, BitVec.and_self]
    exact Iff.rfl
  have g4 : (Sym.var 4).eval (c13.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g4
  have q0 := nv_eq ((nv_and2 g4 g4).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have hv2 : Ok' x { v with sp := g 19 } := ⟨hv.ok, hv.F, hv.n, hv.r⟩
  refine At2.walkReach hp h.at2 w13 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl hr ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr ↦ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    obtain ⟨-, rfl, href⟩ := f.got.resolve_right fun h ↦ h.1 e
    refine (exit232 hp href (h.to hv.ok (good232 hv _) hv.F hl e13a fun hp1 hs ↦ ⟨f.ro, f.g4, f.g5⟩)).mono fun st3 ⟨h3, h4⟩ ↦ .inr (.inl ?_)
    exact refused (i := 13) h rfl hans (g19.trans e) h3 (hr.trans h4)
  · have e := isF q hl.2.1.2.1
    have e0 := isT q0 hl.2.1.1
    obtain ⟨-, hal, rfl⟩ := f.got.resolve_left fun h ↦ e h.1
    refine (s36 (v := { v with sp := g 19 }) hp hv2 (h.to hv.ok (F36.good hv2) hv.F hl e13b fun hp1 hs ↦ ⟨⟨⟨f.ro, f.g4, f.g5⟩, rfl, hal⟩, e0, ?_⟩)).mono fun _ h ↦ .inl ⟨_, h⟩
    exact (nv_add g4 (nv_lit 1)).trans (num_eq (by omega))
  · have e := isF q hl.2.1.2.1
    have e0 := isF q0 hl.2.1.1
    obtain ⟨-, hal, rfl⟩ := f.got.resolve_left fun h ↦ e h.1
    refine (eventually_reaches (s19 (v := { v with sp := g 19 }) hp hv2 hset hSs (h.to hv.ok (F24.good19 hv2) hv.F hl e13c fun hp1 hs ↦
      ⟨⟨⟨f.ro, f.g4, f.g5⟩, rfl, hal⟩, by show 0 < v.n; omega, gp8 rfl g4⟩))).bind fun st2 ⟨⟨g2, h2⟩, r2⟩ ↦ ?_
    refine (s24 hp hv2 hmal hSm hfree hSf h2).mono fun st3 h3 ↦ h3.imp (fun h ↦ ⟨_, h⟩) fun h3 ↦ .inr ?_
    obtain ⟨h1, c, r, h4, h5⟩ := h3
    exact ⟨h1, c, r, ⟨((hans.reaches.trans hr).trans r2).trans h4.1, h4.2⟩, h5⟩

end

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {σ : RtState} {m : MachineData} {S k logN : Nat}

/-- The addresses of the read-only regions. -/
@[expose] def roG [Kraken.Labels] (j : Nat) : BitVec 64 :=
  match j with
  | 34 => gotAddr "free"
  | 35 => gotAddr "memset"
  | 40 => addrOf ".LCPI685_0"
  | 41 => addrOf ".LCPI685_7"
  | 42 => addrOf ".LCPI685_1"
  | 43 => addrOf ".LCPI685_2"
  | 44 => addrOf ".LCPI685_3"
  | 45 => addrOf ".LCPI685_4"
  | 46 => addrOf ".LCPI685_5"
  | 47 => addrOf ".LCPI685_6"
  | 48 => addrOf ".LCPI685_8"
  | _ => gotAddr "malloc"

/-- **What the precondition gives.** -/
theorem ok_of (h : SkPre rt S σ logN m) (hS : 64 ≤ S) : Ok (fx rt σ m S) := by
  have hrt := h.rt
  have hsg : ∀ t ∈ tableRegions tables, Regions σ m S [t] := fun t ht ↦
    ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact h.apart.2.1 t ht, List.pairwise_singleton _ _⟩
  have hmt : ∀ t ∈ tableRegions tables, Mapped m.dmem t.1 t.2 := fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (h.tables u hu).2.1
  have hoffT : ∀ q, InRegions (tableRegions tables) q → _ := fun q ⟨r, hr, hq⟩ ↦
    region_off (q := q) hrt.1 (hsg r hr) (fun r' hr' ↦ by rw [List.mem_singleton.mp hr']; exact hmt r hr) ⟨r, List.mem_singleton_self _, hq⟩
  have hoffW := fun q hq ↦ region_off (q := q) (rs := [(reg m .rdi, 24)]) hrt.1 h.apart.1 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact h.result) hq
  have hno : ∀ {q}, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ HeapBase σ m [] q := fun hs ho hb ↦ by
    rcases hb with hb | hb | ⟨_, hb, -⟩
    · exact ho hb
    · rw [Option.isNone_iff_eq_none.mp hb] at hs; cases hs
    · cases hb
  have hg : ∀ l ∈ ["malloc", "free", "memset"], l ∈ runtimeSyms := by decide
  refine ⟨hrt.1, hS, h.rule.1, (by decide : 64 % 16 = 0), fun q hq ↦ ?_, fun q hq ↦ (hoffW q hq).2.2.1, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · obtain ⟨i, hi, e⟩ := exists_off (b := (rspOf m - BitVec.ofNat 64 S, S + 8)) hq
      exact ⟨hno (by rw [e]; exact hrt.1.2.2 i hi) (hrt.2.2.2.1 q hq), fun l hl i hi e ↦ hrt.2.2.2.2.2 l hl i hi (e ▸ hq)⟩
    · obtain ⟨h1, h2, -, h4⟩ := hoffW q hq
      exact ⟨hno h1 h2, h4⟩
  · rcases hq with ⟨l, hl, hq⟩ | hq
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
      obtain ⟨h1, h2, h3⟩ := hrt.2.2.2.2.1.1 l (hg l hl)
      exact ⟨hno (h1.1 i hi) (h3 i hi), fun hs ↦ hs.elim (hrt.2.2.2.2.2 l (hg l hl) i hi) fun hs ↦ (hoffW _ hs).2.2.2 l (hg l hl) i hi rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hoffT q hq
      refine ⟨hno h1 h2, fun hs ↦ hs.elim h3 fun ⟨r', hr', hq'⟩ ↦ ?_⟩
      obtain ⟨r, hr, hq⟩ := hq
      exact apart_not (h.apart.2.2 r hr r' hr') (h.apart.2.1 r hr).1.1 (h.apart.1.1 r' hr').1.1 hq hq'

/-- A constant's region. -/
theorem tab_in (h : SkPre rt S σ logN m) {t : Label × List UInt8} (ht : t ∈ tables) {n : Nat} (hn : t.2.length = n) (h0 : 0 < n) : In (fx rt σ m S).Rd (addrOf t.1) n := by
  subst hn
  exact ⟨(h.tables t ht).2.2.1, h0, fun i hi ↦ .inr ⟨_, List.mem_map_of_mem ht, inRange_lt hi⟩⟩

/-- A word of a constant. -/
theorem tab_word (h : SkPre rt S σ logN m) {l : Label} {bs : List UInt8} (ht : (l, bs) ∈ tables) {A : Cut2} {g : Nat → BitVec 64} {r n o w : Nat} (hb : (A.regions g)[r]? = some (addrOf l, n))
    (hw : ∀ i < 8, bs[o + i]? = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 w) i)) :
    ∀ i < 8, m.dmem.get? ((A.envAt k g m).base r + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf ((Sym.lit w).eval (A.envAt k g m)) i) := fun i hi ↦ by
  rw [show (A.envAt k g m).base r = addrOf l from Env.base_eq hb]
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp (hw i hi)
  exact ((h.tables _ ht).1.1 _ h1).trans (congrArg some h2)

theorem ros_of (h : SkPre rt S σ logN m) : Ros (fx rt σ m S) (gotAddr "malloc") (gotAddr "free") (gotAddr "memset") (addrOf ".LCPI685_0") (addrOf ".LCPI685_7") (addrOf ".LCPI685_1")
    (addrOf ".LCPI685_2") (addrOf ".LCPI685_3") (addrOf ".LCPI685_4") (addrOf ".LCPI685_5") (addrOf ".LCPI685_6") (addrOf ".LCPI685_8") where
  h18 := Fx.of_got h.rt (by decide) (by decide)
  h34 := Fx.of_got h.rt (by decide) (by decide)
  h35 := Fx.of_got h.rt (by decide) (by decide)
  h40 := tab_in h (t := (".LCPI685_0", _)) (.head _) (by decide) (by decide)
  h41 := tab_in h (t := (".LCPI685_7", _)) (.tail _ (.head _)) (by decide) (by decide)
  h42 := tab_in h (t := (".LCPI685_1", _)) (.tail _ (.tail _ (.head _))) (by decide) (by decide)
  h43 := tab_in h (t := (".LCPI685_2", _)) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) (by decide)
  h44 := tab_in h (t := (".LCPI685_3", _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide) (by decide)
  h45 := tab_in h (t := (".LCPI685_4", _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide) (by decide)
  h46 := tab_in h (t := (".LCPI685_5", _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide) (by decide)
  h47 := tab_in h (t := (".LCPI685_6", _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by decide) (by decide)
  h48 := tab_in h (t := (".LCPI685_8", _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by decide) (by decide)
  al40 := h.align.1
  al48 := h.align.2

/-- **The entry is at the first cut.** -/
theorem enter (h : SkPre rt S σ logN m) (hS : 64 ≤ S) :
    HAt (fx rt σ m S) k c0 [] (fun g _ ↦ Base (fx rt σ m S) ⟨logN, reg m .rdi, 0, 0⟩ g) (g0 (fx rt σ m S) roG) ⟨m, Host.addrOf k⟩ := by
  have hok := ok_of h hS
  have hrt := h.rt
  have hp : Hp (fx rt σ m S) [] m := Hp.start (x := fx rt σ m S) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun _ h ↦ absurd h List.not_mem_nil) h.rule.2
  have hb : Base (fx rt σ m S) ⟨logN, reg m .rdi, 0, 0⟩ (g0 (fx rt σ m S) roG) := ⟨ros_of h, h.rsi, rfl⟩
  have hR : HeapWalk.Regs (fx rt σ m S) c0 [] (g0 (fx rt σ m S) roG) :=
    wbR (v := ⟨logN, reg m .rdi, 0, 0⟩) ((L0.cut_shape _ _ _ _ _ _ _ _ _).good rfl (by decide) hok hp (hb.ros trivial) trivial trivial .nil trivial) hb rfl rfl
  refine .enter hok hp hR rfl rfl rfl (allOf_get ⟨.inl rfl, .inr (got_word hrt (l := "malloc") (by decide) (r := 1) (n := 8) rfl), .inr (got_word hrt (l := "free") (by decide) (r := 2) (n := 8) rfl),
    .inr (got_word hrt (l := "memset") (by decide) (r := 3) (n := 8) rfl), ?_⟩) (allOf_get ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) (fun _ h ↦ absurd h List.not_mem_nil) hb
  have t0 := fun (o w : Nat) ↦ tab_word (k := k) h (l := ".LCPI685_0") (.head _) (A := c0) (g := g0 (fx rt σ m S) roG) (r := 4) (n := 32) (o := o) (w := w) rfl
  have t7 := fun (o w : Nat) ↦ tab_word (k := k) h (l := ".LCPI685_7") (.tail _ (.head _)) (A := c0) (g := g0 (fx rt σ m S) roG) (r := 5) (n := 32) (o := o) (w := w) rfl
  have t8 := fun (o w : Nat) ↦ tab_word (k := k) h (l := ".LCPI685_8") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (A := c0) (g := g0 (fx rt σ m S) roG) (r := 12) (n := 16) (o := o) (w := w) rfl
  exact ⟨.inr (t0 0 1 (by decide)), .inr (t0 8 2 (by decide)), .inr (t0 16 3 (by decide)), .inr (t0 24 4 (by decide)),
    .inr (t7 0 0 (by decide)), .inr (t7 8 1 (by decide)), .inr (t7 16 2 (by decide)), .inr (t7 24 3 (by decide)),
    .inr (tab_word h (l := ".LCPI685_1") (.tail _ (.tail _ (.head _))) (r := 6) (n := 8) (o := 0) rfl (by decide)),
    .inr (tab_word h (l := ".LCPI685_2") (.tail _ (.tail _ (.tail _ (.head _)))) (r := 7) (n := 8) (o := 0) rfl (by decide)),
    .inr (tab_word h (l := ".LCPI685_3") (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (r := 8) (n := 8) (o := 0) rfl (by decide)),
    .inr (tab_word h (l := ".LCPI685_4") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (r := 9) (n := 8) (o := 0) rfl (by decide)),
    .inr (tab_word h (l := ".LCPI685_5") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (r := 10) (n := 8) (o := 0) rfl (by decide)),
    .inr (tab_word h (l := ".LCPI685_6") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (r := 11) (n := 8) (o := 0) rfl (by decide)),
    .inr (t8 0 4709207666867968768 (by decide)), .inr (t8 8 11061596826530399192 (by decide)), trivial⟩

omit [Host] in
/-- The values, as the contract has them. -/
theorem ks_of {n : Nat} {p : BitVec 64} {d : MachineData} (h : Has (n + 1) sk p d) (hw : NoWrap p (8 * (n + 1))) (hm : Mapped d.dmem p (8 * (n + 1))) :
    KsAt d.dmem p (ProverAsm.Model.Whir.Induce.evalSkAtVks n).toList := by
  have hu := Has.usizes h hm hw
  have key := ProverAsm.Commit.X64.Keep.ksAt_ofFn (R := n + 1) (c := 1) (d := d.dmem) (a := p) (f := fun r _ ↦ ProverAsm.Model.Whir.Induce.vanAt r (ProverAsm.Model.Whir.Induce.basisK r))
    (by rw [Nat.mul_one]; exact hw) fun r hr l hl ↦ by
      obtain rfl : l = 0 := by omega
      have := (hu.2 r (by simpa using hr)).2
      simp only [List.getElem_map, List.getElem_range] at this
      rw [Nat.mul_one, Nat.add_zero]
      have e : (sk r).toUInt64 = (ProverAsm.Model.Whir.Induce.vanAt r (ProverAsm.Model.Whir.Induce.basisK r)).lane := UInt64.toNat_inj.mp (by
        rw [show (sk r).toUInt64.toNat = sk r % 2 ^ 64 from rfl, Nat.mod_eq_of_lt (show sk r < 2 ^ 64 from num_lt _)]; rfl)
      rw [e] at this
      exact this
  have e : (ProverAsm.Model.Whir.Induce.evalSkAtVks n).toList = List.ofFn (n := (n + 1) * 1) fun i ↦ ProverAsm.Model.Whir.Induce.vanAt (i.val / 1) (ProverAsm.Model.Whir.Induce.basisK (i.val / 1)) := by
    have hs := ProverAsm.Model.Whir.Induce.size_evalSkAtVks n
    refine List.ext_getElem (by rw [Array.length_toList, hs, List.length_ofFn, Nat.mul_one]) fun i h1 h2 ↦ ?_
    rw [Array.length_toList, hs] at h1
    rw [List.getElem_ofFn, Array.getElem_toList, Array.getElem_eq_getD 0, ProverAsm.Model.Whir.Induce.evalSkAtVks_getD n i (by omega)]
    simp only [Nat.div_one]
  rw [e]
  exact key

/-- **`eval_sk_at_vks` meets its contract.** -/
theorem sk_spec (hp : Placed code k) {Sm Ss Sf : Nat} (hmal : MallocSpec rt Sm) (hset : MemsetSpec rt Ss) (hfree : FreeSpec rt Sf) (hSm : Sm + 64 ≤ S) (hSs : Ss + 64 ≤ S) (hSf : Sf ≤ S) :
    SkSpec k rt S := by
  intro σ n m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have h0 := enter (k := k) hpre (by omega)
  have hn := hpre.small
  have hv : Ok' (fx rt σ m S) ⟨n, reg m .rdi, 0, 0⟩ := ⟨ok_of hpre (by omega), rfl, hn, by
    obtain ⟨h1, h2, h3⟩ := in_region hpre.apart.1 (r := (reg m .rdi, 24)) (List.mem_singleton_self _) (by show 0 < 24; decide)
    exact ⟨h1, h2, h3⟩⟩
  have f := h0.p
  refine At2.walkReach hp h0.at2 w0 ⟨rfl, trivial⟩ ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * (n + 1) := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r0b]
    exact nv_toNat ((nv_add (nv_mul (gv f.g4) 8) (nv_lit 8)).trans (num_eq (by show n * 8 + 8 = _; omega))) (by omega)
  refine (h0.mallocN hv.ok hl.1 hl.2.2 hmal hSm r0a r0c hrdi (by omega) rfl (σ := []) (res := [(.rax, 19)]) (lim := [])
      (P' := fun new' ↦ F13 (fx rt σ m S) ⟨n, reg m .rdi, 0, 0⟩ new') e0 fun d2 new' hg hp2 hs ↦ ?_).bind fun st2 ⟨⟨new', h2⟩, h3⟩ ↦ ?_
  · have hF : F13 (fx rt σ m S) ⟨n, reg m .rdi, 0, 0⟩ new' (gC [] [(.rax, 19)] [] (c0.envAt k (g0 (fx rt σ m S) roG) m) d2) d2 := ⟨⟨f.ro, f.g4, f.g5⟩,
      hg.imp id fun ⟨a, al, b, _⟩ ↦ ⟨a, al 3 (by decide) (by omega), b⟩⟩
    obtain ⟨g1, g2⟩ := F13.good (k := k) hv new' _ _ hF hp2
    exact ⟨g1, g2, hF⟩
  have lib : ∀ {i : Nat} {st : MachineState}, (i, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn code 0 code.length → Refused k (i + 1) ⟨m, Host.addrOf k⟩ st → StageStop (skStage k) ⟨m, Host.addrOf k⟩ st := fun hi h ↦
    .lib (malloc_mem hi) (Or.inl h.1) h.2
  refine (s13 hp hv hmal hSm hfree hSf hset hSs h2 (h3.pre hr1)).mono fun st3 h ↦ ?_
  rcases h with ⟨sp, h⟩ | h | h
  · refine .inl ⟨h.pc, h.rsp, ?_⟩
    obtain ⟨σ', h1, h2', h3', h4'⟩ := h.hp.post hv.ok rfl h.saved h.out
    have hmem : (sp, 8 * (n + 1)) ∈ [(sp, 8 * (n + 1))] := List.mem_singleton_self _
    have hW : (fx rt σ m S).Wr = InRange (reg m .rdi) 24 := by
      funext q
      exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
    rw [hW] at h1
    have hU' : ∀ {a : BitVec 64} {n : Nat}, WordAt st3.data.dmem a 8 n → n < 2 ^ 64 → UsizeAt st3.data.dmem a n := fun h h' ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h h'
    have hl : (ProverAsm.Model.Whir.Induce.evalSkAtVks n).toList.length = n + 1 := by rw [Array.length_toList, ProverAsm.Model.Whir.Induce.size_evalSkAtVks]
    have hsz := h.hp.size hmem
    have w0 : UsizeAt st3.data.dmem (reg m .rdi) (n + 1) := by
      have := hU' h.w0 (show n + 1 < 2 ^ 64 by omega)
      rwa [BitVec.add_zero] at this
    refine ⟨σ', sp, h1, h2', h3', h4' _ hmem, ⟨⟨n + 1, w0, hU' h.w1 sp.isLt, by rw [hl]; exact hU' h.w2 (show n + 1 < 2 ^ 64 by omega), by rw [hl], by omega, hsz.2.2.1, h.al8⟩, ?_⟩, w0, h.hp.2⟩
    exact ks_of h.has (h.hp.noWrap hmem) (fun i hi ↦ (h.hp.byte hmem (inRange_lt hi)).1)
  · exact .inr (lib (i := 12) (by decide +kernel) h)
  · exact .inr (lib (i := 28) (by decide +kernel) h)

end

end

#guard_axioms sk_spec

end ProverX64V3Clmul.Whir.EvalSk
