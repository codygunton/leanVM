module

public import ProverX64V3Clmul.Whir.FoldLsbFn.Head
public import ProverX64V3Clmul.Whir.FoldLsbFn.Site
public import ProverX64V3Clmul.Whir.FnDisp.Alone
public import ProverX64V3Clmul.Whir.FoldLsb.Run
import ProverAsm.Heavy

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
  frame : ∀ w ∈ (⟨0, 16, 8, .var 26⟩ :: saved : List Write), ∃ v, WordAt st.data.dmem (F0 m - 8#64 + BitVec.ofNat 64 w.off) 8 v ∧
    v = (match w.v with | .var 26 => itA sc | .var 16 => word m.dmem (rspOf m) | .var 7 => reg m .rbp | .var 15 => reg m .r15 | .var 14 => reg m .r14 | .var 13 => reg m .r13
      | .var 12 => reg m .r12 | _ => reg m .rbx).toNat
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
  rw [e, F0]; bv_omega

/-- **A word of the frame** before the tasks. -/
theorem wd (hA : HAt (fx rt S σ sc m) k (cT i ret) new (PT sc xs.length Q new) g st) {o : Nat} {s : Sym} {v : BitVec 64} (hw : (⟨0, o, 8, s⟩ : Write) ∈ (cT 0 0).words)
    (hv : s.eval ((cT i ret).envAt k g st.data) = v) : WordAt st.data.dmem (F0 m - 8#64 + BitVec.ofNat 64 o) 8 v.toNat := by
  have hw : (⟨0, o, 8, s⟩ : Write) ∈ (cT i ret).words := by rw [words_eq]; exact hw
  have := ProverAsm.Witness.X64.Tramp.Run.wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.at2.m.known _ hw i hi
  have hb : ((cT i ret).envAt k g st.data).base 0 = F0 m - 8#64 := g17_eq hA
  rw [hb, hv] at this
  exact this

theorem off8 (m : MachineData) (o : Nat) : F0 m - 8#64 + BitVec.ofNat 64 (o + 8) = F0 m + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, show F0 m + BitVec.ofNat 64 o = F0 m - 8#64 + 8#64 + BitVec.ofNat 64 o by rw [BitVec.sub_add_cancel], BitVec.add_assoc, BitVec.add_comm 8#64]
  rfl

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
  rw [e, hw.byte hj, get?_of_word (fun j hj ↦ ?_) hj, LibcWitness.byteOf_eq]
  · have := h.rt.1.2.2 (S + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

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
  have hin := (fxApart h).2 hr
  have hq : InRange a bs.length (a + BitVec.ofNat 64 j) := inRange_lt hj
  rw [B.region hc hin hq (by rw [hb j hj]; rfl) fun hx ↦ (fxApart h).1 hr hx hq]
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
      width := by decide
      noWrap := ⟨nw (o := 48) (by decide), nw (o := 72) (by decide), nw (o := 112) (by decide)⟩
      mapped := fun j hj ↦ (hA.hp.byte hmem (inRange_lt hj)).1
      fits := hsz.2.2.2
      apart := fun q hq hr ↦ ?_
      src := ⟨w (o := 64) (by decide) (ptrV hA 88), w (o := 88) (s := .var 4) (by decide) (hF .rsi), ?_, ?_, kept h B mrr h.r, ⟨h.x.1, kept h B mx h.x.2⟩, by omega, nw (o := 64) (by decide),
        nw (o := 88) (by decide), (hc.apart.entry (List.mem_append_left _ (by simp [fn, rw]))).1.1, ⟨kept h B (bs := shuffle ++ shuffle) (List.mem_append_right _ t0) b0, h.align (".LCPI723_0", shuffle ++ shuffle) (by simp [tables])⟩,
        ⟨kept h B (bs := shuffle) (List.mem_append_right _ t1) b1, h.align (".LCPI723_1", shuffle) (by simp [tables])⟩⟩ } }⟩
  · have hs := (fxOk h hS).scr q
    refine hs.2 ?_
    have hx : x ∈ ([(4, 4), (16, 8), (56, 8), (24, 8)] : List (Nat × Nat)) := hx
    show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (simp only at hx'; rw [in_iff (by omega) (by decide)] at hx'; omega)
  · have hrt := B.since.new hlive hfresh hq
    rcases reads q hr with ⟨r1, r2, -⟩ | ⟨t, ht, r1, r2⟩
    · exact hc.stk_disp (hc.stk.2 (show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8 by omega)) (FnDisp.rt_disp hrt)
    · exact hc.reg_disp ht r1 r2 (FnDisp.rt_disp hrt)
  · rw [show (envOf m (g 24)).u + 8#64 = F0 m + BitVec.ofNat 64 96 from two 88 8]
    have := w (o := 96) (s := .var 3) (by decide) (v3 h hA)
    rwa [len64] at this
  · rw [show (envOf m (g 24)).u + 16#64 = F0 m + BitVec.ofNat 64 104 from two 88 16]
    exact w (o := 104) (s := .var 2) (by decide) (hF .rcx)

#guard_axioms jobIn

end

end ProverX64V3Clmul.Whir.FoldLsbFn
