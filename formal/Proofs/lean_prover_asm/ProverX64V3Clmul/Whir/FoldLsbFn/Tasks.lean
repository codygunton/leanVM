module

public import ProverX64V3Clmul.Whir.FoldLsbFn.Head
public import ProverX64V3Clmul.Whir.FoldLsbFn.Site
public import ProverX64V3Clmul.Whir.FnDisp.Alone
public import ProverX64V3Clmul.Whir.FoldLsb.Run
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks
import ProverAsm.Heavy
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks

/-!
# `fold_lsb`: its tasks (x86-64)

`jobIn`: the state before the tasks is one where the job's claims can run, its environment in the frame and its buffer new. `pooled`: the tasks on the pool, from `c59`. `lone`: the function runs them
itself, or there is none, from `c173`. Both end at `Mid`, before `IN_TASK` is cleared.
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables tlsIndexRegions)
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Runtime.X64.DispSite (FrW in_iff)
open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Chunks (FoldLsbAt foldLsbJob foldLsb_ok foldLsbLabel shuffle)
open ProverX64V3Clmul.Whir.FnDisp (Before Since JobIn Done Geo off_of_inRange)

set_option Elab.async false

@[expose] public section

/-- RSP in the body. -/
def F0 (m : MachineData) : BitVec 64 := rspOf m - 184#64

/-- What the function writes besides its stack and its buffer: `IN_TASK`, the result. -/
def Xw [Kraken.Labels] (sc : Scratches) (m : MachineData) (q : BitVec 64) : Prop := InRange (itA sc) 1 q ∨ InRange (reg m .rdi) 24 q

/-- The frame's words that the tail reads, by their offset from RSP: `IN_TASK`'s address, the return address, the caller's registers. -/
def frameW [Kraken.Labels] (sc : Scratches) (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, itA sc), (184, word m.dmem (rspOf m)), (176, reg m .rbp), (168, reg m .r15), (160, reg m .r14), (152, reg m .r13), (144, reg m .r12), (136, reg m .rbx)]

/-- **The job's environment**, in the frame, with the buffer `p`. -/
def envOf (m : MachineData) (p : BitVec 64) : FoldLsbAt where
  data := F0 m + 48#64
  e := F0 m + 72#64
  cl := F0 m + 64#64
  v := F0 m + 112#64
  base := p
  u := F0 m + 88#64
  xp := reg m .rsi
  rp := reg m .rcx

abbrev jobOf [Kraken.Labels] (m : MachineData) (p : BitVec 64) (xs : List E) (r : E) : Chunks.ChunkJob := foldLsbJob (envOf m p) xs r (xs.length / 2)

/-- **The elements made**: each pair of `xs` folded at `r`. -/
def Made (d : DataMem) (p : BitVec 64) (xs : List E) (r : E) : Prop :=
  ∀ j < xs.length / 2, ∀ i < 24, d.get? (p + BitVec.ofNat 64 (24 * j + i)) =
    some ((ProverAsm.Model.Whir.Recursive.interp (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) r).toBytes.getD i 0)

/-- **The tasks done**, `IN_TASK` still set: at directive `180`. -/
structure Mid [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (xs : List E) (r : E) (m : MachineData) (p : BitVec 64) (σ2 : RtState)
    (l2 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  rsp : rspOf st.data = F0 m
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 (xs.length / 2)
  r14 : reg st.data .r14 = reg m .rdi
  rbp : reg st.data .rbp = p
  since : Since (fn rt S σ T pool wp cell sc xs m) σ2 l2 st.data (Xw sc m)
  frame : ∀ q ∈ frameW sc m, WordAt st.data.dmem (F0 m + BitVec.ofNat 64 q.1) 8 q.2.toNat
  ptr : p ≠ 0 ∧ p.toNat % 8 = 0
  buf : 0 < xs.length / 2 → (p, 24 * (xs.length / 2)) ∈ σ2.live ∧ (p, 24 * (xs.length / 2)) ∉ σ.live ∧ (∀ i < T, (p, 24 * (xs.length / 2)) ≠ lineBlock (l2 i)) ∧ Made st.data.dmem p xs r

end

theorem words_eq (i ret : Nat) : (cT i ret).words = (cT 0 0).words := rfl

public section

variable [Host] {rt : Runtime} {S Sd : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {xs : List E} {r : E} {m : MachineData} {k i ret : Nat}
  {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)} {Q : Prop}

/-- The frame's numbers. -/
theorem frN (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) : (F0 m).toNat + 184 = (rspOf m).toNat ∧ S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ o ≤ 184, (F0 m + BitVec.ofNat 64 o).toNat = (F0 m).toNat + o) ∧ (F0 m - 8#64).toNat + 8 = (F0 m).toNat := by
  obtain ⟨h1, h2, -⟩ := h.rt.1
  have hF : 192 ≤ S := hS
  have e : (F0 m).toNat = (rspOf m).toNat - 184 := by unfold F0; rw [BitVec.toNat_sub]; simp; omega
  refine ⟨by omega, h1, h2, fun o ho ↦ ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_sub]; simp; omega

theorem g17_eq (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) : g 17 = F0 m - 8#64 := by
  have e : g 17 = rspOf m - BitVec.ofNat 64 F := base_eq hA.at2.fixed
  rw [e, F0]; show rspOf m - 192#64 = rspOf m - 184#64 - 8#64; bv_omega

/-- **A word of the frame** before the tasks. -/
theorem wd (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) {o : Nat} {s : Sym} {v : BitVec 64} (hw : (⟨0, o, 8, s⟩ : Write) ∈ (cT 0 0).words)
    (hv : s.eval ((cT i ret).envAt k g st.data) = v) : WordAt st.data.dmem (F0 m - 8#64 + BitVec.ofNat 64 o) 8 v.toNat := by
  have hw : (⟨0, o, 8, s⟩ : Write) ∈ (cT i ret).words := by rw [words_eq]; exact hw
  have hb : ((cT i ret).envAt k g st.data).base 0 = F0 m - 8#64 := g17_eq hA
  refine wordAt_of_digits v.isLt fun j hj ↦ ?_
  have := hA.at2.m.known _ hw j hj
  rw [hb, hv] at this
  rw [add_ofNat_add, ← LibcWitness.byteOf_eq]; exact this

omit [Host] in
theorem off8 (m : MachineData) (o : Nat) : F0 m - 8#64 + BitVec.ofNat 64 (o + 8) = F0 m + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add]; bv_omega

/-- A pointer into the frame. -/
theorem ptrV (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval ((cT i ret).envAt k g st.data) = F0 m + BitVec.ofNat 64 o := by
  show ((cT i ret).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [show ((cT i ret).envAt k g st.data).base 0 = F0 m - 8#64 from g17_eq hA, BitVec.ofInt_natCast, off8]

theorem xw_rw (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (q : BitVec 64) (hq : Xw sc m q) : InRegions (rw xs sc m) q ∧ (m.dmem.get? q).isSome := by
  rcases hq with hq | hq <;> obtain ⟨j, hj, e⟩ := off_of_inRange hq
  · exact ⟨⟨_, it_mem, hq⟩, by rw [e]; exact h.inTask.1 j hj⟩
  · exact ⟨⟨_, List.mem_cons_self, hq⟩, by rw [e]; exact h.result j hj⟩

/-- **The state before the tasks against the entry.** -/
theorem bef (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) :
    ∃ σ1, Heap rt σ m (fx rt S σ sc m).St [] new [] σ1 st.data ∧ Before (fn rt S σ T pool wp cell sc xs m) σ1 st.data (Xw sc m) := by
  have hc := fnOk h
  obtain ⟨⟨σ1, hh⟩, -⟩ := hA.hp
  have hh : Heap rt σ m (fx rt S σ sc m).St [] new [] σ1 st.data := hh
  obtain ⟨n1, n2, n3, -, n5⟩ := frN h hS
  refine ⟨σ1, hh, .of_heap hc (fun q hq ↦ (xw_rw h q hq).1) hh (fun q hq ↦ hq.imp_right .inl) fun q h1 h2 ↦ ?_⟩
  have h1 := (hc.stk (q := q)).1 h1
  have h3 := mt ((fxOk h hS).scr q).2 h2
  have h3 : ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat) := h3
  have h1 : (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := h1
  obtain ⟨j, hj, e⟩ : ∃ j < 8, q = rspOf m + BitVec.ofNat 64 j := ⟨q.toNat - (rspOf m).toNat, by omega, by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := q.isLt; omega⟩
  have hw := wd hA (o := 192) (s := .var 16) (by decide) hA.at2.fixed.ret
  have e0 : F0 m - 8#64 + BitVec.ofNat 64 192 = rspOf m := by rw [F0]; bv_omega
  rw [e0] at hw
  have hm : Mapped m.dmem (rspOf m) 8 := fun j hj ↦ by
    have := h.rt.1.2.2 (S + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  rw [e, hw.byte hj]
  exact ((get?_of_word hm hj).trans (congrArg some (LibcWitness.byteOf_eq _ _))).symm

/-- What the function only reads is none that it writes, and is an argument's. -/
theorem fxApart (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) {t : BitVec 64 × Nat} (hr : t ∈ [(reg m .rsi, 24 * xs.length), (reg m .rcx, 24)] ++ ro) :
    (∀ {q}, Xw sc m q → ¬ InRange t.1 t.2 q) ∧ t ∈ rw xs sc m ++ ro := by
  have hc := fnOk h
  have hpw : (rw xs sc m).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := h.apart.pw
  have nw : ∀ {t}, t ∈ rw xs sc m → NoWrap t.1 t.2 := fun ht ↦ (h.apart.entry (List.mem_append_left _ ht)).1.1
  have m1 : (reg m .rdi, 24) ∈ rw xs sc m := by simp [rw]
  have m2 : (reg m .rsi, 24 * xs.length) ∈ rw xs sc m := by simp [rw]
  have m3 : (reg m .rcx, 24) ∈ rw xs sc m := by simp [rw]
  simp only [rw, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
  obtain ⟨⟨a1, a2, -⟩, ⟨-, a3⟩, a4, -⟩ := hpw
  rcases List.mem_append.1 hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨fun hx hq ↦ hx.elim (fun hx ↦ not_both_apart (nw m2) (nw it_mem) a3 hq hx) fun hx ↦ not_both_apart (nw m1) (nw m2) a1 hx hq, List.mem_append_left _ m2⟩
    · exact ⟨fun hx hq ↦ hx.elim (fun hx ↦ not_both_apart (nw m3) (nw it_mem) a4 hq hx) fun hx ↦ not_both_apart (nw m1) (nw m3) a2 hx hq, List.mem_append_left _ m3⟩
  · exact ⟨fun hx hq ↦ hx.elim (fun hx ↦ hc.rw_ro it_mem hr hx hq) fun hx ↦ hc.rw_ro m1 hr hx hq, List.mem_append_right _ hr⟩

/-- The regions that the function reads and does not write keep their bytes. -/
theorem kept (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) {σ1 : RtState} {s : MachineData} (B : Before (fn rt S σ T pool wp cell sc xs m) σ1 s (Xw sc m)) {a : BitVec 64} {bs : List UInt8}
    (hr : (a, bs.length) ∈ [(reg m .rsi, 24 * xs.length), (reg m .rcx, 24)] ++ ro) (hb : BytesAt m.dmem a bs) : BytesAt s.dmem a bs := fun j hj ↦ by
  have hc := fnOk h
  obtain ⟨hno, hin⟩ := fxApart h hr
  have hq : InRange a bs.length (a + BitVec.ofNat 64 j) := inRange_lt hj
  rw [B.region hc hin hq (by show (m.dmem.get? _).isSome = true; rw [hb j hj]; rfl) fun hx ↦ hno hx hq]
  exact hb j hj

/-- **The job's claims can run.** -/
theorem jobIn (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) (hpos : 0 < xs.length / 2) :
    ∃ σ1, JobIn (fn rt S σ T pool wp cell sc xs m) (jobOf m (g 24) xs r) (F0 m) 136 (FrW site (F0 m)) σ1 st.data (Xw sc m) := by
  obtain ⟨σ1, hh, B⟩ := bef h hS hA
  have hc := fnOk h
  have hF := hA.at2.fixed.regs
  obtain ⟨⟨-, h23, hnz, hal, hnew⟩, -⟩ := hA.p
  rw [ite_eq_right (by omega)] at hnew
  have hmem : (g 24, 24 * (xs.length / 2)) ∈ new := by rw [hnew]; exact List.mem_singleton_self _
  obtain ⟨n1, n2, n3, n4, n5⟩ := frN h hS
  have hn := len_lt h
  have hF' : 192 ≤ S := hS
  -- a word of the environment, by its place from RSP
  have w : ∀ {o : Nat} {s : Sym} {v : BitVec 64}, (⟨0, o + 8, 8, s⟩ : Write) ∈ (cT 0 0).words → s.eval ((cT i ret).envAt k g st.data) = v → WordAt st.data.dmem (F0 m + BitVec.ofNat 64 o) 8 v.toNat :=
    fun hw hv ↦ by rw [← off8]; exact wd hA hw hv
  have two : ∀ a b : Nat, F0 m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = F0 m + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fr : ∀ {o b : Nat} {q : BitVec 64}, InRange (F0 m + BitVec.ofNat 64 o) b q → 0 < b → o + b ≤ 136 → (48 ≤ o ∧ o + b ≤ 56 ∨ 64 ≤ o) →
      (F0 m).toNat ≤ q.toNat ∧ q.toNat < (F0 m).toNat + 136 ∧ ¬ FrW site (F0 m) q := fun {o b q} hq hb h1 h2 ↦ by
    rw [in_iff (by omega) hb] at hq
    refine ⟨by omega, by omega, fun ⟨x, hx, hx'⟩ ↦ ?_⟩
    have hx : x ∈ ([(4, 4), (16, 8), (56, 8), (24, 8)] : List (Nat × Nat)) := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (simp only at hx'; rw [in_iff (by omega) (by decide)] at hx'; omega)
  have t0 : (addrOf ".LCPI723_0", 32) ∈ ro := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI723_0", shuffle ++ shuffle), by simp [tables], rfl⟩))
  have t1 : (addrOf ".LCPI723_1", 16) ∈ ro := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI723_1", shuffle), by simp [tables], rfl⟩))
  have b0 : BytesAt m.dmem (addrOf ".LCPI723_0") (shuffle ++ shuffle) := (h.tables (".LCPI723_0", shuffle ++ shuffle) (by simp [tables])).1.1
  have b1 : BytesAt m.dmem (addrOf ".LCPI723_1") shuffle := (h.tables (".LCPI723_1", shuffle) (by simp [tables])).1.1
  have rlen : r.toBytes.length = 24 := rfl
  have xlen : (xs.flatMap E.toBytes).length = 24 * xs.length := Chunks.es_length xs
  have mr : ∀ {a : BitVec 64} {bs : List UInt8} {q}, (a, bs.length) ∈ [(reg m .rsi, 24 * xs.length), (reg m .rcx, 24)] ++ ro → BytesAt m.dmem a bs → InRange a bs.length q →
      ∃ t ∈ rw xs sc m ++ ro, InRange t.1 t.2 q ∧ (m.dmem.get? q).isSome := fun hr hb hq ↦ by
    obtain ⟨j, hj, e⟩ := off_of_inRange hq
    exact ⟨_, (fxApart h hr).2, hq, by rw [e, hb j hj]; rfl⟩
  have mx : (reg m .rsi, (xs.flatMap E.toBytes).length) ∈ [(reg m .rsi, 24 * xs.length), (reg m .rcx, 24)] ++ (ro : List (BitVec 64 × Nat)) := by rw [xlen]; exact List.mem_cons_self
  have mrr : (reg m .rcx, r.toBytes.length) ∈ [(reg m .rsi, 24 * xs.length), (reg m .rcx, 24)] ++ (ro : List (BitVec 64 × Nat)) := List.mem_cons_of_mem _ List.mem_cons_self
  have reads : ∀ q, (jobOf m (g 24) xs r).Reads q → ((F0 m).toNat ≤ q.toNat ∧ q.toNat < (F0 m).toNat + 136 ∧ ¬ FrW site (F0 m) q) ∨
      ∃ t ∈ rw xs sc m ++ ro, InRange t.1 t.2 q ∧ (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq | hq | hq | hq | hq | hq
    · exact .inl (fr (o := 48) (b := 8) hq (by decide) (by decide) (by decide))
    · exact .inl (fr (o := 72) (b := 16) hq (by decide) (by decide) (by decide))
    · exact .inl (fr (o := 112) (b := 24) hq (by decide) (by decide) (by decide))
    · exact .inl (fr (o := 64) (b := 8) hq (by decide) (by decide) (by decide))
    · exact .inl (fr (o := 88) (b := 24) hq (by decide) (by decide) (by decide))
    · exact .inr (mr (bs := r.toBytes) mrr h.r hq)
    · exact .inr (mr (bs := xs.flatMap E.toBytes) mx h.x.2 (by rw [xlen]; exact hq))
    · exact .inr (mr (bs := shuffle ++ shuffle) (List.mem_append_right _ t0) b0 hq)
    · exact .inr (mr (bs := shuffle) (List.mem_append_right _ t1) b1 hq)
  have hlive : (g 24, 24 * (xs.length / 2)) ∈ σ1.live := hh.mem_live hmem
  have hfresh : (g 24, 24 * (xs.length / 2)) ∉ σ.live := fun hl ↦ hh.fresh _ hmem ⟨hl, List.not_mem_nil⟩
  have hsz := hA.hp.size hmem
  have len64 : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
  have half64 : (BitVec.ofNat 64 (xs.length / 2)).toNat = xs.length / 2 := by rw [BitVec.toNat_ofNat]; omega
  have nw : ∀ {o b : Nat}, o + b ≤ 184 → NoWrap (F0 m + BitVec.ofNat 64 o) b := fun {o b} hb ↦ by unfold NoWrap; rw [n4 o (by omega)]; omega
  refine ⟨σ1, {
    before := B
    wr := xw_rw h
    ok := foldLsb_ok ..
    pos := hpos
    live := hlive
    new := hfresh
    reads := reads
    fw := fun q ⟨x, hx, hx'⟩ ↦ ?_
    inv := {
      data := w (o := 48) (by decide) (ptrV hA 72)
      cl := w (o := 72) (by decide) (ptrV hA 64)
      view := by rw [show (jobOf m (g 24) xs r).e + 8#64 = F0 m + BitVec.ofNat 64 80 from two 72 8]; exact w (o := 80) (by decide) (ptrV hA 112)
      base := w (o := 112) (s := .var 24) (by decide) rfl
      widthAt := by rw [show (jobOf m (g 24) xs r).v + 8#64 = F0 m + BitVec.ofNat 64 120 from two 112 8]; exact w (o := 120) (s := .lit 2048) (by decide) rfl
      len := by
        rw [show (jobOf m (g 24) xs r).v + 16#64 = F0 m + BitVec.ofNat 64 128 from two 112 16]
        have := w (o := 128) (s := .var 23) (by decide) h23
        rwa [half64] at this
      width := show 0 < 2048 by decide
      noWrap := ⟨nw (o := 48) (by decide), nw (o := 72) (by decide), nw (o := 112) (by decide)⟩
      mapped := fun j hj ↦ (hA.hp.byte hmem (inRange_lt hj)).1
      fits := hsz.2.2.2
      apart := fun q hq hr ↦ ?_
      src := ⟨w (o := 64) (by decide) (ptrV hA 88), w (o := 88) (s := .var 4) (by decide) (hF .rsi), ?_, ?_, kept h B mrr h.r, ⟨h.x.1, kept h B mx h.x.2⟩, by omega, nw (o := 64) (by decide),
        nw (o := 88) (by decide), (hc.apart.entry (r := (reg m .rcx, 24)) (List.mem_append_left _ (by simp [fn, rw]))).1.1, ⟨kept h B (bs := shuffle ++ shuffle) (List.mem_append_right _ t0) b0, h.align (".LCPI723_0", shuffle ++ shuffle) (by simp [tables])⟩,
        ⟨kept h B (bs := shuffle) (List.mem_append_right _ t1) b1, h.align (".LCPI723_1", shuffle) (by simp [tables])⟩⟩ } }⟩
  · have hrt := B.since.new hlive hfresh hq
    rcases reads q hr with ⟨r1, r2, -⟩ | ⟨t, ht, r1, r2⟩
    · exact hc.stk_disp (hc.stk.2 (show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8 by omega)) (FnDisp.rt_disp hrt)
    · exact hc.reg_disp ht r1 r2 (FnDisp.rt_disp hrt)
  · rw [show (envOf m (g 24)).u + 8#64 = F0 m + BitVec.ofNat 64 96 from two 88 8]
    have := w (o := 96) (s := .var 3) (by decide) (v3 h hA)
    rwa [len64] at this
  · rw [show (envOf m (g 24)).u + 16#64 = F0 m + BitVec.ofNat 64 104 from two 88 16]
    exact w (o := 104) (s := .var 2) (by decide) (hF .rcx)
  · have hs := (fxOk h hS).scr q
    refine hs.2 ?_
    have hx : x ∈ ([(4, 4), (16, 8), (56, 8), (24, 8)] : List (Nat × Nat)) := hx
    show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (simp only at hx'; rw [in_iff (by omega) (by decide)] at hx'; omega)

#guard_axioms jobIn

/-- The words that the tail reads, before the tasks. -/
theorem frame0 (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) : ∀ q ∈ frameW sc m, WordAt st.data.dmem (F0 m + BitVec.ofNat 64 q.1) 8 q.2.toNat := by
  have hF := hA.at2.fixed.regs
  intro q hq
  simp only [frameW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [← off8]
  · exact wd hA (s := .var 26) (by decide) hA.p.2.1
  · exact wd hA (s := .var 16) (by decide) hA.at2.fixed.ret
  · exact wd hA (s := .var 7) (by decide) (hF .rbp)
  · exact wd hA (s := .var 15) (by decide) (hF .r15)
  · exact wd hA (s := .var 14) (by decide) (hF .r14)
  · exact wd hA (s := .var 13) (by decide) (hF .r13)
  · exact wd hA (s := .var 12) (by decide) (hF .r12)
  · exact wd hA (s := .var 1) (by decide) (hF .rbx)

/-- These words after the tasks. -/
theorem frame1 (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) {s e : MachineData} {J : Chunks.ChunkJob} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (D : Done (fn rt S σ T pool wp cell sc xs m) J (F0 m) (FrW site (F0 m)) s (Xw sc m) σ2 l2 e)
    (h0 : ∀ q ∈ frameW sc m, WordAt s.dmem (F0 m + BitVec.ofNat 64 q.1) 8 q.2.toNat) : ∀ q ∈ frameW sc m, WordAt e.dmem (F0 m + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦ by
  have hc := fnOk h
  obtain ⟨n1, n2, n3, n4, n5⟩ := frN h hS
  have hF' : 192 ≤ S := hS
  have ho : q.1 = 8 ∨ 136 ≤ q.1 ∧ q.1 ≤ 184 := by
    simp only [frameW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine (h0 q hq).of_agree fun j hj ↦ ?_
  have e1 : (F0 m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j).toNat = (F0 m).toNat + q.1 + j := by
    rw [BitVec.toNat_add, n4 _ (by omega), BitVec.toNat_ofNat]; omega
  refine D.keep _ (hc.stk_disp (hc.stk.2 (show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8 by omega))) (.inr (by omega)) fun ⟨x, hx, hx'⟩ ↦ ?_
  have hx : x ∈ ([(4, 4), (16, 8), (56, 8), (24, 8)] : List (Nat × Nat)) := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> (simp only at hx'; rw [in_iff (by omega) (by decide)] at hx'; omega)

/-- The buffer after the tasks. -/
theorem buf1 {s e : MachineData} {σ1 σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {p : BitVec 64} {X : BitVec 64 → Prop} {Fw : BitVec 64 → Prop}
    (J : JobIn (fn rt S σ T pool wp cell sc xs m) (jobOf m p xs r) (F0 m) 136 Fw σ1 s X)
    (D : Done (fn rt S σ T pool wp cell sc xs m) (jobOf m p xs r) (F0 m) Fw s X σ2 l2 e) :
    (p, 24 * (xs.length / 2)) ∈ σ2.live ∧ (p, 24 * (xs.length / 2)) ∉ σ.live ∧ (∀ i < T, (p, 24 * (xs.length / 2)) ≠ lineBlock (l2 i)) ∧ Made e.dmem p xs r :=
  ⟨D.live, J.new, D.line, D.out⟩

theorem geo (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) {S1 : Nat} (hS : S1 + 184 ≤ S) (hS' : F ≤ S) : Geo (fn rt S σ T pool wp cell sc xs m) (F0 m) 136 184 S1 :=
  ⟨(frN h hS').1, by decide, hS⟩

/-- **The tasks on the pool.** -/
theorem pooled (hp : Placed Whir.WhirFoldLsb.code k) {kc : Nat} (hpc : Placed Closure0Closure0Closure0.code kc) (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : Sd + 320 ≤ S)
    (hS7 : 760 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hA : HAt (fx rt S σ sc m) k c59 new (PT sc xs.length (2 ≤ T ∧ 2 ≤ xs.length / 2) new) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ2 l2, Mid k rt S σ T pool wp cell sc xs r m (g 24) σ2 l2 st') st := by
  have hdr : drainFrame = 128 := rfl
  have hS' : F ≤ S := by show 192 ≤ S; omega
  have hn := len_lt h
  obtain ⟨⟨hgs, h23, hnz, hal, hnew⟩, h26, h27, hT, h2⟩ := hA.p
  obtain ⟨σ1, J⟩ := jobIn (i := 59) (ret := 0) h hS' hA (by omega)
  obtain ⟨n1, n2, n3, n4, n5⟩ := frN h hS'
  have hv : VtableSlotAt m.dmem (addrOf site.vt) vtableCall (Kraken.label! foldLsbLabel) := h.vtables (site.vt, foldLsbLabel) (List.mem_singleton_self _)
  have hr : (addrOf site.vt, vtableCall + 8) ∈ (ro : List (BitVec 64 × Nat)) := by simp [ro, vtableRegions, dispatchVtables, vtables, site]
  have hrsp : rspOf st.data = F0 m := (hA.at2.m.regs .rsp (.ptr 0 8) rfl).trans ((ptrV (i := 59) (ret := 0) hA 0).trans (BitVec.add_zero _))
  have h15 : reg st.data .r15 = BitVec.ofNat 64 (tasksOf xs.length) := (hA.at2.m.regs .r15 (.var 27) rfl).trans h27
  have htk : FnDisp.tasks (jobOf m (g 24) xs r) = tasksOf xs.length := rfl
  have hsm : tasksOf xs.length < 2 ^ 62 := by unfold tasksOf; omega
  refine (J.pooled (C := site) (d := 184) (Sd := Sd) site_ok hp (fnOk h) (geo h (by omega) hS') hT (by have : (rspOf m).toNat % 16 = 8 := h.rule.1; omega) hv hr (fun _ h ↦ (nomatch h)) rfl ?_ (htk ▸ hsm) hd hbud
    (FoldLsb.foldLsb_run kc hpc rt Sd T (addrOf site.vt) cell (envOf m (g 24)) xs r _ _ hS7) hA.at2.pc hrsp hA.hp.2).mono fun st' ⟨e1, e2, e3, e4, σ2, l2, D⟩ ↦ ⟨σ2, l2, ?_⟩
  · show _ = (reg st.data .r15).toNat
    rw [h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htk
  have rg : ∀ p ∈ ([(.rbx, .kept), (.r14, .win 56), (.rbp, .win 24)] : List (Reg64 × ProverAsm.Runtime.X64.DispSite.RV)), reg st'.data p.1 = p.2.val site.slots st.data (F0 m) p.1 := e4
  exact {
    pc := e1
    rsp := e2
    df := e3
    rbx := (rg (.rbx, .kept) List.mem_cons_self).trans ((hA.at2.m.regs .rbx (.var 23) rfl).trans h23)
    r14 := (rg (.r14, .win 56) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ((hA.at2.m.regs .r14 (.var 5) rfl).trans (hA.at2.fixed.regs .rdi))
    rbp := (rg (.rbp, .win 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans (hA.at2.m.regs .rbp (.var 24) rfl)
    since := D.since
    frame := frame1 h hS' D (frame0 (i := 59) (ret := 0) hA)
    ptr := ⟨hnz, hal⟩
    buf := fun _ ↦ buf1 J D }

#guard_axioms pooled

omit [Host] in
theorem k173 : w173.S0.mem = [] ∧ writesWithin w173.S1 [(0, 0, 8)] = true ∧ (w173.S0.reg .rsp = some (.ptr 0 8) ∧ w173.S0.reg .rbx = some (.var 23) ∧ w173.S0.reg .r14 = some (.var 5) ∧
    w173.S0.reg .rbp = some (.var 24)) ∧ w173.S1.reg .rsp = some (.ptr 0 0) ∧ w173.S1.reg .rbx = some (.var 23) ∧ w173.S1.reg .r14 = some (.var 5) ∧ w173.S1.reg .rbp = some (.var 24) ∧
    w173.S1.reg .rdi = some (.ptr 0 56) ∧ w173.S1.reg .rsi = some (.lit 0) ∧ w173.S1.reg .rdx = some (.var 27) := by decide +kernel

/-- **The trampoline called alone.** -/
theorem alone {kc : Nat} (hpc : Placed Closure0Closure0Closure0.code kc) (p : BitVec 64) (hpos : 0 < xs.length / 2) : (jobOf m p xs r).Alone 760 (Kraken.label! foldLsbLabel) := by
  have he : (Kraken.label! foldLsbLabel : Int64) = Host.addrOf kc := hpc.label (j := 0) rfl
  rw [he]
  exact FnDisp.alone_of (foldLsb_ok _ xs r _) (Nat.le_refl _) FoldLsb.mapped hpos (show 0 < 2048 by decide) fun c m h tr hl ↦ FoldLsb.loop ⟨hpc, hl, h⟩

/-- **The tasks by the function itself**, or none. -/
theorem lone (hp : Placed Whir.WhirFoldLsb.code k) {kc : Nat} (hpc : Placed Closure0Closure0Closure0.code kc) (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : 952 ≤ S)
    (hA : HAt (fx rt S σ sc m) k c173 new (PT sc xs.length True new) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ2 l2, Mid k rt S σ T pool wp cell sc xs r m (g 24) σ2 l2 st') st := by
  have hS' : F ≤ S := by show 192 ≤ S; omega
  have hn := len_lt h
  have hc := fnOk h
  obtain ⟨k0, k1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6, b7⟩ := k173
  obtain ⟨⟨hgs, h23, hnz, hal, hnew⟩, h26, h27, -⟩ := hA.p
  obtain ⟨n1, n2, n3, n4, n5⟩ := frN h hS'
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0)).eval (c173.envAt k g st.data) = decide (xs.length / 2 = 0) :=
    Slots.isZero_ev (a := .var 23) h23 (by omega)
  have h5 : g 5 = reg m .rdi := hA.at2.fixed.regs .rdi
  refine hA.at2.walk hp w173 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc1⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc1⟩ ↦ ?_, trivial⟩
  · -- no task
    have h0 : xs.length / 2 = 0 := of_decide_eq_true (hz.symm.trans hcd.1)
    obtain ⟨σ1, -, B⟩ := bef (i := 173) (ret := 180) h hS' hA
    have hd : st1.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.at2.wf k0
    refine .done _ ⟨σ1, sc.lines, {
      pc := hpc1
      rsp := (hm.regs .rsp _ a1).trans ((ptrV (i := 173) (ret := 180) hA 0).trans (BitVec.add_zero _))
      df := hm.df.trans hA.hp.2
      rbx := (hm.regs .rbx _ a2).trans h23
      r14 := (hm.regs .r14 _ a3).trans h5
      rbp := hm.regs .rbp _ a4
      since := B.since.quiet hc (W := fun _ ↦ False) (fun q _ ↦ by rw [hd]) (fun q hq ↦ by rw [hd]; exact hq) (xw_rw h) fun _ h ↦ h.elim
      frame := by rw [hd]; exact frame0 (i := 173) (ret := 180) hA
      ptr := ⟨hnz, hal⟩
      buf := fun h ↦ by omega }⟩
  · have hpos : 0 < xs.length / 2 := Nat.pos_of_ne_zero (of_decide_eq_false (hz.symm.trans hcd.1))
    obtain ⟨σ1, J⟩ := jobIn (i := 173) (ret := 180) h hS' hA hpos
    have hsp : rspOf st1.data = F0 m - 8#64 := by
      refine (hm.regs .rsp _ b1).trans ?_
      show (c173.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [show (c173.envAt k g st.data).base 0 = F0 m - 8#64 from g17_eq (i := 173) (ret := 180) hA]; exact BitVec.add_zero _
    have hst1 : st1 = ⟨st1.data, Kraken.label! foldLsbLabel⟩ := by obtain ⟨d, pc⟩ := st1; exact congrArg _ hpc1.1
    have hret : retOf st1.data = Host.addrOf (k + 180) := hpc1.2
    have hsm : tasksOf xs.length < 2 ^ 62 := by unfold tasksOf; omega
    have run := J.alone (S1 := 760) (d := 184) hc (geo h (by omega) hS') (by have : (rspOf m).toNat % 16 = 8 := h.rule.1; omega) (alone hpc (g 24) hpos) (e := st1.data) hsp ?_ (hm.kept_ro hA.at2.wf) (hm.df.trans hA.hp.2)
      ((hm.regs .rdi _ b5).trans (ptrV (i := 173) (ret := 180) hA 48)) (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ b6]; rfl)
      (by rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ b7).trans h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)
    · rw [hst1]
      refine run.mono fun st' ⟨e1, e2, e3, e4, D⟩ ↦ ⟨σ1, sc.lines, {
        pc := e1.trans hret
        rsp := e2
        df := e3
        rbx := (e4 .rbx rfl).trans ((hm.regs .rbx _ b2).trans h23)
        r14 := (e4 .r14 rfl).trans ((hm.regs .r14 _ b3).trans h5)
        rbp := (e4 .rbp rfl).trans (hm.regs .rbp _ b4)
        since := D.since
        frame := frame1 h hS' D (frame0 (i := 173) (ret := 180) hA)
        ptr := ⟨hnz, hal⟩
        buf := fun _ ↦ buf1 J D }⟩
    · refine (hm.sameOutside_within hA.at2.wf k1).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ ↦ ?_
      rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨rfl, -⟩ := hA.regs.frame hb
      rw [g17_eq (i := 173) (ret := 180) hA] at h1 h2
      simp only at h1 h2
      omega

#guard_axioms lone

end

end ProverX64V3Clmul.Whir.FoldLsbFn
