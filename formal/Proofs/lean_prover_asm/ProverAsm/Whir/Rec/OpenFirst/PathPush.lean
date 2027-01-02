module

public import ProverAsm.Whir.Rec.OpenFirst.PathToks
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a digest's block goes to the list of the tokens (x86-64)

`path_push`: from directive 4037, where the list has room, to 4049.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp b rr e : BitVec 64} {tc K : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat} {xs : List UInt8}
  {k : Nat} {s0 st : MachineState} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
include H hAr hS hp

local notation "Path'" => PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS
local notation "Go" => Eventually (step1 Host.exe)

/-- **The token is written.** -/
theorem path_push (h : Path' recFrame [(b, 32)] σ' tp tc ts ks st.data) (hc : 8 * ks.length ≤ P.cS) (hlt : ts.length < tc) (hxl : xs.length = 32) (hb : BytesAt st.data.dmem b xs) (w96 : FrWord m0 96 K st.data)
    (w560 : FrWord m0 560 e.toNat st.data) (hpc : st.pc = Host.addrOf (k + 4037)) (hbp : reg st.data .rbp = P.sp) (h15 : reg st.data .r15 = rr) (hbx : reg st.data .rbx = BitVec.ofNat 64 ts.length) (h13 : reg st.data .r13 = b) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 4049) → Path' recFrame [] σ' tp tc (ts ++ [(b, xs)]) ks st'.data → FrSame m0 recFrame (recFrame + 8 + 8) [(1184, 1192)] st.data.dmem st'.data.dmem → reg st'.data .rbp = P.sp → reg st'.data .r15 = rr →
      reg st'.data .r8 = BitVec.ofNat 64 K → reg st'.data .r9 = e → reg st'.data .r10 = BitVec.ofNat 64 P.c → reg st'.data .rsi = fr m0 3136 → Reaches s0 st' → Go Z st') : Go Z st := by
  obtain ⟨m1, m2, m3, hnd⟩ := h.mem
  have hk := h.kept
  have ht : tp.toNat + 24 * tc < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ m1)).2.2.2.2.2
  let es : List (BitVec 64 × Nat) := [(tp + BitVec.ofNat 64 (24 * ts.length), 24)]
  let rs : List (BitVec 64) := [P.sp, b, 0, rr, 0, BitVec.ofNat 64 ts.length]
  have p2 := part_ok hk m1 (o := 24 * ts.length) (n := 24) (by show _ ≤ 24 * tc; omega) (by decide)
  have hE : Extra S m0 st.data es := extra_of H hk (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 23, _, m1, 24 * ts.length, rfl, by show 24 * ts.length + 24 ≤ 24 * tc; omega⟩) (List.pairwise_singleton _ _)
  have hO : InOwn ([(b, 32)] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) es := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_, m1, p2.2.2.2.2⟩
  have hA : Mid8At m0 es p4037 (mg m0 st.data es rs []) := rfl
  let E := p4037.envAt k (mg m0 st.data es rs []) st.data
  have b1 : E.base 1 = tp + BitVec.ofNat 64 (24 * ts.length) := base8' (i := 0) hA rfl
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have f1176 : (NativeRustcX64.Sym.var (1000 + 1176)).eval E = tp := (gv h.ptr).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have f48 := gv (h.word 0 rfl)
  have f96 := gv w96
  have f560 : (NativeRustcX64.Sym.var (1000 + 560)).eval E = e := (gv w560).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have v23 : (NativeRustcX64.Sym.var 23).eval E = BitVec.ofNat 64 ts.length := rfl
  have i1 := nv_add v23 (b := .lit 1) (y := 1) rfl
  have al1 : (NativeRustcX64.Sym.bin .add .W64 (.var 2176) (.bin .mul .W64 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2))) (.lit 8))).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine (pv_add (a := .var (1000 + 1176)) (E := E) (i := 0) (f1176.trans (p0 tp)) (nv_mul (nv_add v23 (nv_mul v23 2)) 8) (n := 24 * ts.length) (by omega)).trans ?_
    rw [b1]
    exact at0 _
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4037 hA hE hO hpc (us := [1176, 48, 96, 560]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp, h15, hbx, h13, trivial⟩ trivial ⟨al1, trivial⟩ trivial
    ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  rw [← List.append_assoc] at hnd
  have hnT : ∀ x ∈ [(b, 32)] ++ tokBs ts ++ (P.sp, P.cS) :: own1, x ∈ [(b, 32)] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) ∧ x ≠ (tp, 24 * tc) := fun x hx ↦ by
    refine ⟨?_, fun e ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hx ⊢
      grind
    · subst e
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd hx
      grind
  obtain ⟨hm, hsame⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 1192, 1200), (1, 0, 24)]) H hAr (Mid.start (L := [(1184, 1192)]) (R := (ps, proverStateBytes) :: ([(b, 32)] ++ tokBs ts ++ (P.sp, P.cS) :: own1)) hk) hS hA hE hO
    (fun x hx ↦ (List.mem_cons.mp hx).imp_right fun h ↦ (hnT x h).1) hl rfl (by omega) rfl rfl
    ⟨.inl ⟨rfl, by decide⟩, .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, m1, fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ hk.own_ps H m1 (q := tp) (inRange_self (by show 0 < 24 * tc; omega)) (by rw [Prod.mk.injEq] at e; rw [e.1]; exact inRange_self (by decide)))
      fun h ↦ (hnT _ h).2 rfl, p2.2.2.2.2⟩, trivial⟩
  have low : ∀ x < 24 * ts.length, st'.data.dmem.get? (tp + BitVec.ofNat 64 x) = st.data.dmem.get? (tp + BitVec.ofNat 64 x) := fun x hx ↦ by
    have hq := part_ok hk m1 (o := x) (n := 1) (by show _ ≤ 24 * tc; omega) (by decide)
    refine hsame _ (hk.own_stk H m1 (hq.2.2.2.2 _ (inRange_self (by decide)))) fun y hy i' r e1 e2 ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · cases e1
    obtain rfl : i' = 0 := by simpa using e1.symm
    cases e2
    show ¬ ((tp + BitVec.ofNat 64 (24 * ts.length)).toNat + 0 ≤ _ ∧ _)
    rw [p2.2.2.1, hq.2.2.1]
    show ¬ (tp.toNat + 24 * ts.length + 0 ≤ tp.toNat + x ∧ tp.toNat + x < tp.toNat + 24 * ts.length + 24)
    omega
  have t1 : ProverAsm.Runtime.WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * ts.length)) 8 32 := by
    have := word8 hA hl (i := 0) (o := 0) (v := .lit 32) rfl rfl
    rw [BitVec.add_zero] at this
    exact this
  have t2 : ProverAsm.Runtime.WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * ts.length + 8)) 8 b.toNat := by
    have := word8 hA hl (i := 0) (o := 8) (v := .var 19) rfl rfl
    rw [HeapWalk.shift_add] at this
    exact this
  have t3 : ProverAsm.Runtime.WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * ts.length + 16)) 8 32 := by
    have := word8 hA hl (i := 0) (o := 16) (v := .lit 32) rfl rfl
    rw [HeapWalk.shift_add] at this
    exact this
  have w : ∀ {o v : Nat}, o ∈ 1168 :: 1176 :: pathO → FrWord m0 o v st.data → FrWord m0 o v st'.data := fun {o v} ho hw ↦ by
    have := List.all_eq_true.mp (show (1168 :: 1176 :: pathO).all (fun o ↦ clear [(1184, 1192)] o && Nat.ble (o + 8) 7832) = true by decide) _ ho
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hm.frame.frWord hw this.1 this.2
  have msp : (P.sp, P.cS) ∈ (ps, proverStateBytes) :: ([(b, 32)] ++ tokBs ts ++ (P.sp, P.cS) :: own1) := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have mb : (b, 32) ∈ (ps, proverStateBytes) :: ([(b, 32)] ++ tokBs ts ++ (P.sp, P.cS) :: own1) := List.mem_cons_of_mem _ (by simp)
  have hnums : Has ks.length (fun i ↦ ks.getD i 0) P.sp st'.data := h.nums.same fun i hi ↦ by
    have hi' : i < P.cS := Nat.lt_of_lt_of_le hi hc
    exact hm.same (P.sp, P.cS) msp _ (inRange_lt hi')
  have hbytes : BytesAt st'.data.dmem b xs := fun i hi ↦ by
    have hi' : i < 32 := hxl ▸ hi
    rw [← hb i hi]
    exact hm.same (b, 32) mb _ (inRange_lt' hi')
  have hkept : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines ([] ++ (tokBs (ts ++ [(b, xs)]) ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) st'.data := by
    rw [tokBs_snoc, hxl]
    exact hm.kept
  refine cont st' hl.2.2 ?_ hm.frame (leaf_reg hl (v := .var 18) rfl) (leaf_reg hl (v := .var 21) rfl) ((leaf_reg hl (v := .var (1000 + 96)) rfl).trans f96) ((leaf_reg hl (v := .var (1000 + 560)) rfl).trans f560)
    ((leaf_reg hl (v := .var (1000 + 48)) rfl).trans f48) ((leaf_reg hl (v := .ptr 0 3144) rfl).trans (ptr8 hA 3136)) hr'
  exact {
    kept := hkept
    frame := (h.frame.trans hm.frame).mono (by decide)
    same := h.same.trans (hm.same.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (by simp [hx]))
    words := fun p hp ↦ w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PathN.mem hp))) (h.words p hp)
    toks := (h.toks.keep low fun x hx q hq ↦ hm.same x (List.mem_cons_of_mem _ (by simp [hx])) q hq).snoc ⟨by show WordAt _ _ 8 xs.length; rw [hxl]; exact t1, t2, by show WordAt _ _ 8 xs.length; rw [hxl]; exact t3, hbytes⟩
    cap := w List.mem_cons_self h.cap
    ptr := w (List.mem_cons_of_mem _ List.mem_cons_self) h.ptr
    len := by
      have := fr8 hA hl (o := 1184) (v := .bin .add .W64 (.var 23) (.lit 1)) rfl
      rw [show NativeRustcX64.Sym.eval _ _ = _ from i1, toNat_of (by omega)] at this
      rw [List.length_append]
      exact this
    le := by rw [List.length_append]; exact hlt
    nums := hnums
    r14 := hm.r14.trans h.r14 }

end

end

end ProverAsm.Whir.Rec.OpenFirst
