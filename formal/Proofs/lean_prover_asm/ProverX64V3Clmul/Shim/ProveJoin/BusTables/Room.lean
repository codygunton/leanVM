module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frees
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Heavy

/-!
# The constants' sum and the products' copy

`copy_room`: after the free of the new form's coefficients, the constants are added, the running form's products get room (the buffer grows if it has none), and the new form's products are copied after them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- The registers after the copy: the table, its first column, `free`, the numbers of products, and the new form's address. -/
structure Regs6 [Kraken.Labels] (m0 : MachineData) (t p : BitVec 64) (kf kg : Nat) (m : MachineData) : Prop where
  t : reg m .r15 = t
  p : reg m .rbp = p
  free : reg m .r14 = (Kraken.label! "free").toBitVec
  new : reg m .r12 = BitVec.ofNat 64 kg
  form : reg m .r13 = fr m0 1344
  old : reg m .rbx = BitVec.ofNat 64 kf

end

public section

theorem frWords_nine {m0 : MachineData} {d : DataMem} {o : Nat} {v0 v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64} (h0 : WordAt d (fr m0 o) 8 v0.toNat) (h1 : WordAt d (fr m0 (o + 8)) 8 v1.toNat) (h2 : WordAt d (fr m0 (o + 16)) 8 v2.toNat)
    (h3 : WordAt d (fr m0 (o + 24)) 8 v3.toNat) (h4 : WordAt d (fr m0 (o + 32)) 8 v4.toNat) (h5 : WordAt d (fr m0 (o + 40)) 8 v5.toNat) (h6 : WordAt d (fr m0 (o + 48)) 8 v6.toNat) (h7 : WordAt d (fr m0 (o + 56)) 8 v7.toNat)
    (h8 : WordAt d (fr m0 (o + 64)) 8 v8.toNat) : FrWords m0 d o [v0, v1, v2, v3, v4, v5, v6, v7, v8] := fun i hi ↦ by
  have hi : i < 9 := hi
  interval_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem isG_iff [Kraken.Labels] {E : Env} {u v : Sym} {t : Bool} (h : (isG u v).eval E = t) : t = true ↔ (v.eval E).toNat < (u.eval E).toNat := by
  have h' : (!((SBool.cmp .ult .W64 u v).eval E) && !((SBool.cmp .eq .W64 u v).eval E)) = t := h
  have h1 := ult_iff (E := E) (u := u) (v := v) rfl
  have h2 : (SBool.cmp .eq .W64 u v).eval E = true ↔ u.eval E = v.eval E := bv_eq64 rfl
  rw [← h', Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, h1, h2, ← BitVec.toNat_inj]
  omega

theorem sub_nat {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : BinOp.sub.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ - BitVec.setWidth 64 _) = _
  simp only [BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem five_eval [Kraken.Labels] {E : Env} {v : Sym} {x : Nat} (h : v.eval E = BitVec.ofNat 64 x) : (five v).eval E = BitVec.ofNat 64 (40 * x) := by
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (v.eval E) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (v.eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = _
  rw [h, mul_nat, mul_nat, add_nat]
  congr 1
  omega

theorem end_eval [Kraken.Labels] {E : Env} {u v : Sym} {p : BitVec 64} {x : Nat} (hu : u.eval E = p) (h : v.eval E = BitVec.ofNat 64 x) : (ad u (.bin .shl .W64 (ad v (ml v 4)) (.lit 3))).eval E = p + BitVec.ofNat 64 (40 * x) := by
  refine (bv_add64 _ _).trans ?_
  rw [hu]
  refine congrArg (p + ·) ?_
  show BinOp.shl.apply .W64 (BinOp.add.apply .W64 (v.eval E) (BinOp.mul.apply .W64 (v.eval E) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3) = _
  rw [h, mul_nat, add_nat, shl3_nat]
  congr 1
  omega

theorem copied_get {d d' : DataMem} {a b : BitVec 64} {n : Nat} (hm : Mapped d b n) (h : BytesAt d' a (NativeRustcX64.bytesOf d b n)) : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i) := fun i hi ↦ by
  have h1 := h i (by simpa [NativeRustcX64.bytesOf] using hi)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [h1, hv]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hv]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {b : Bool} {t p ca pf pb : BitVec 64} {n cap : Nat} {cf : E} {ps qs : List (Nat × Nat × E)}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The copy of the new form's products** after the running form's. -/
theorem copy_at (hcpy : MemcpySpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "memcpy")
    (hret : retOf st.data = Host.addrOf (k + at2 b 5099 5241)) (hs : Reaches s0 st) (M : Regs6 m0 t p ps.length qs.length st.data) (r1 : reg st.data .rdi = pf + BitVec.ofNat 64 (40 * ps.length)) (r2 : reg st.data .rsi = pb)
    (r3 : reg st.data .rdx = BitVec.ofNat 64 (40 * qs.length)) (h0 : qs.length ≠ 0) (hfit : ps.length + qs.length ≤ cap) (hcap : 40 * cap < 2 ^ 63) (hpf : (pf, 40 * cap) ∈ own) (hpb : (pb, 40 * qs.length) ∈ own)
    (hne : (pf, 40 * cap) ≠ (pb, 40 * qs.length)) (F : FrWords m0 st.data.dmem 320 (formWords n ca cap pf ps.length cf)) (P : ProdsAt st.data.dmem pf ps) (Q : ProdsAt st.data.dmem pb qs)
    (cont : ∀ st', st'.pc = Host.addrOf (k + at2 b 5099 5241) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Regs6 m0 t p ps.length qs.length st'.data →
      FrWords m0 st'.data.dmem 320 (formWords n ca cap pf ps.length cf) → ProdsAt st'.data.dmem pf (ps ++ qs) → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ∉ [(pf, 40 * cap)])) st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, wf, -, -, -, -⟩ := own_live h hpf
  obtain ⟨mb, -, -, -, -, -⟩ := own_live h hpb
  have wf' : pf.toNat + 40 * cap ≤ 2 ^ 64 := wf
  refine copy_step H hcpy hSr h hpc hs hpf hpb hne (o := 40 * ps.length) (n := 40 * qs.length) (by omega) (by simp only; omega) le_rfl r1 r2 (by rw [r3, BitVec.toNat_ofNat]; omega) fun st' hk A hby hsame ↦ ?_
  have wd := (inRange_part (o := 40 * ps.length) (n := 40 * qs.length) wf (by simp only; omega) (by omega)).1
  have sv := A.regs
  refine cont st' (A.pc.trans hret) hk ⟨(sv .r15 rfl).trans M.t, (sv .rbp rfl).trans M.p, (sv .r14 rfl).trans M.free, (sv .r12 rfl).trans M.new, (sv .r13 rfl).trans M.form, (sv .rbx rfl).trans M.old⟩
    (F.keep A.frame rfl (by show 320 + 72 ≤ 2888; omega)) ?_ A.frame A.blocks A.reach
  refine prodsAt_append (ProverAsm.Bus.X64.Sret.prodsAt_congr P fun i hi ↦ hsame _ hpf _ (inRange_lt' (by simp only; omega)) fun hx ↦ ?_) (prodsAt_moved Q wd (copied_get mb hby))
    (by rw [List.length_append]; unfold NoWrap; omega)
  have e1 : (pf + BitVec.ofNat 64 i).toNat = pf.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e2 : (pf + BitVec.ofNat 64 (40 * ps.length)).toNat = pf.toNat + 40 * ps.length := toNat_add_ofNat _ _ (by omega)
  have := (inRange_iff wd).mp hx
  simp only [e1, e2] at this
  omega

/-- The value of a pointer into the frame. -/
theorem fp_eval {E : Env} (hE : E.base 0 = frameBase m0) (o : Nat) : (fp o).eval E = fr m0 o := (ptr_eval E 0 (o + 8) hE).trans (H.xslot o)

/-- **The constants' sum and the products' copy.** -/
theorem copy_room (hcpy : MemcpySpec rt Sr) (hgrow : Runtime.ReserveStopFor Runtime.AllocAbort coreReserveSym 40 8 rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k)
    (stop : ∀ c st', Reaches s0 c → c.pc = Kraken.label! coreReserveSym → Reaches c st' → Runtime.AllocAbort st' → R st')
    (hpc : st.pc = Host.addrOf (k + at2 b 5078 5221)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) {cb cg : BitVec 64} {c : E}
    (M : Mid ⟨t, p, BitVec.ofNat 64 ps.length, cg, cb, BitVec.ofNat 64 qs.length, lim c 0, lim c 1, lim c 2⟩ b st.data) (F : FrWords m0 st.data.dmem 320 (formWords n ca cap pf ps.length cf)) (w1 : WordAt st.data.dmem (fr m0 192) 8 pb.toNat)
    (P : ProdsAt st.data.dmem pf ps) (Q : ProdsAt st.data.dmem pb qs) (hfit : ps.length ≤ cap) (hcap : 40 * cap < 2 ^ 63) (hfew : ps.length + qs.length < 2 ^ 52) (hptr : pf ≠ 0 ∧ pf.toNat % 8 = 0)
    (hpf : ∀ b ∈ prodBlock pf cap, b ∈ own) (hpb : ∀ b ∈ prodBlock pb qs.length, b ∈ own) (hne : ∀ b ∈ prodBlock pf cap, b ∉ prodBlock pb qs.length)
    (cont : ∀ st' σ'' cap' pf', st'.pc = Host.addrOf (k + at2 b 5099 5241) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (prodBlock pf' cap' ++ own.filter (· ∉ prodBlock pf cap)) st'.data → Regs6 m0 t p ps.length qs.length st'.data →
      FrWords m0 st'.data.dmem 320 (formWords n ca cap' pf' ps.length (cf + c)) → ProdsAt st'.data.dmem pf' (ps ++ qs) → ps.length + qs.length ≤ cap' → 40 * cap' < 2 ^ 63 → pf' ≠ 0 ∧ pf'.toNat % 8 = 0 →
      FrSame m0 [(344, 360), (368, 392)] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ∉ prodBlock pf cap)) st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let kf := ps.length
  let kg := qs.length
  let cr : Car := ⟨t, p, BitVec.ofNat 64 ps.length, cg, cb, BitVec.ofNat 64 qs.length, lim c 0, lim c 1, lim c 2⟩
  have nd : ∀ {p : BitVec 64} {c : Nat}, (prodBlock p c).Nodup := fun {p c} ↦ by
    unfold prodBlock
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  -- the held blocks, in the order of the end
  have sub : ∀ {σ1 : RtState} {m1 : MachineData}, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ1 lines' own m1 → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ1 lines' (prodBlock pf cap ++ own.filter (· ∉ prodBlock pf cap)) m1 := fun hk ↦
    hk.sub (fun b hb ↦ (List.mem_append.mp hb).elim (hpf b) fun hb ↦ (List.mem_filter.mp hb).1)
      (List.nodup_append.mpr ⟨nd, (own_nodup h).filter _, fun b hb c hc e ↦ by subst e; simpa [hb] using (List.mem_filter.mp hc).2⟩)
  have f5 : ∀ i < 9, WordAt st.data.dmem (fr m0 (320 + 8 * i)) 8 ((formWords n ca cap pf ps.length cf).getD i 0).toNat := F
  have full : ∀ {E : Env} {t : Bool} {i : Nat}, E.vars 35 = BitVec.ofNat 64 qs.length → E.vars 21 = BitVec.ofNat 64 cap → E.vars i = BitVec.ofNat 64 ps.length → (isG (.var 35) (.bin .sub .W64 (.var 21) (.var i))).eval E = t →
      (t = true ↔ cap < ps.length + qs.length) := fun {E t i} e1 e2 e3 hx ↦ by
    refine (isG_iff hx).trans ?_
    show (BinOp.sub.apply .W64 (E.vars 21) (E.vars i)).toNat < (E.vars 35).toNat ↔ _
    rw [e1, e2, e3, sub_nat hfit (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  let gs : List (BitVec 64) := cr.ghosts (BitVec.ofNat 64 cap) (BitVec.ofNat 64 ps.length) pf pb (lim cf 0) (lim cf 1) (lim cf 2) 0 0 (gotAddr "memcpy") 0
  have hlen : ghosts m0 gs (len0 b) = BitVec.ofNat 64 ps.length := by cases b <;> rfl
  -- the words after the sum of the constants
  have words : ∀ {d : DataMem} {E : Env}, (∀ i, E.vars i = ghosts m0 gs i) → FrSame m0 [(368, 392)] st.data.dmem d → AllOf (fun w ↦ WordAt d (place m0 E w) 8 (w.v.eval E).toNat) sums → FrWords m0 d 320 (formWords n ca cap pf ps.length (cf + c)) := fun {d E} he hf hw ↦ by
    obtain ⟨g0, g1, g2, -⟩ := hw
    have keep : ∀ i < 6, WordAt d (fr m0 (320 + 8 * i)) 8 ((formWords n ca cap pf ps.length cf).getD i 0).toNat := fun i hi ↦ hf.word (by interval_cases i <;> rfl) (by omega) (f5 i (by omega))
    have g0 : WordAt d (fr m0 368) 8 (BinOp.xor.apply .W64 (E.vars 36) (E.vars 25)).toNat := g0
    have g1 : WordAt d (fr m0 376) 8 (BinOp.xor.apply .W64 (E.vars 37) (E.vars 26)).toNat := g1
    have g2 : WordAt d (fr m0 384) 8 (BinOp.xor.apply .W64 (E.vars 27) (E.vars 38)).toNat := g2
    rw [he, he, bv_xor64] at g0 g1 g2
    refine frWords_nine (keep 0 (by omega)) (keep 1 (by omega)) (keep 2 (by omega)) (keep 3 (by omega)) (keep 4 (by omega)) (keep 5 (by omega)) ?_ ?_ ?_
    · rw [lim_add, BitVec.xor_comm]; exact g0
    · rw [lim_add, BitVec.xor_comm]; exact g1
    · rw [lim_add]; exact g2
  have hblk : ∀ v : VecHdr, v.block 40 = prodBlock v.ptr v.cap.toNat := fun v ↦ by
    unfold VecHdr.block prodBlock
    have : v.cap = 0 ↔ v.cap.toNat = 0 := (BitVec.toNat_inj (y := 0)).symm
    by_cases h0 : v.cap = 0
    · rw [ite_eq_left h0, ite_eq_left (this.mp h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun hx ↦ h0 (this.mpr hx))]
  have mem : ∀ {q : BitVec 64} {c : Nat}, c ≠ 0 → (q, 40 * c) ∈ prodBlock q c := fun {q c} h0 ↦ by
    unfold prodBlock
    rw [ite_eq_right h0]
    exact List.mem_singleton.mpr rfl
  have hapart : Apart (gotAddr "memcpy") 8 (gotAddr "free") 8 := (show Apart (gotAddr "free") 8 (gotAddr "memcpy") 8 from (List.pairwise_iff_getElem.mp h.run.1.2.2.2.2) 4 5 (by decide) (by decide) (by decide)).symm
  refine go H hpl h (okRoom b) gs 0 (by cases b <;> decide) rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H h sym_memcpy) (List.pairwise_singleton _ _) (.inl rfl) hs ?_ ?_ (by cases b <;> decide) ⟨rfl, trivial⟩ trivial
    ⟨fun j hj ↦ (M.low j hj).trans (match j with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl), trivial⟩ ⟨trivial, trivial, rfl, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  · cases b
    · exact ⟨M.t, M.p, M.free, M.len, M.top, trivial⟩
    · exact ⟨M.t, M.p, M.k rfl, M.free, M.len, M.top, trivial⟩
  · cases b
    · exact ⟨f5 6 (by omega), f5 7 (by omega), f5 8 (by omega), f5 3 (by omega), f5 4 (by omega), w1, got_word H h sym_memcpy, f5 5 (by omega), trivial⟩
    · exact ⟨f5 6 (by omega), f5 7 (by omega), f5 8 (by omega), f5 3 (by omega), f5 4 (by omega), w1, got_word H h sym_memcpy, trivial⟩
  -- no room: the buffer grows
  · have hroom := (full (i := len0 b) rfl rfl hlen G.conds.1).mp rfl
    have same1 := G.held H h rfl
    have F1 := words (fun _ ↦ rfl) G.frame G.words
    have w1' : WordAt st1.data.dmem (fr m0 192) 8 pb.toNat := G.frame.word rfl (by omega) w1
    obtain ⟨g1, g2, g3, g4, -⟩ := G.regs
    have g4 := g4.trans hlen
    refine go H hpl hk (okGrow b) [t, p, BitVec.ofNat 64 ps.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 qs.length] 0 (by cases b <;> decide) rfl G.pc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) G.reach
      ⟨g1, g2, g4, g3, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ (by cases b <;> decide) ⟨fun st2 G2 hk2 ↦ ?_, trivial⟩
    have same2 := G2.held H hk rfl
    have F2 := F1.keep G2.frame rfl (by show 320 + 72 ≤ 2888; omega)
    have w2' := G2.frame.word rfl (by omega) w1'
    obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, -⟩ := G2.regs
    have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
    have hvb : (⟨BitVec.ofNat 64 cap, pf⟩ : VecHdr).block 40 = prodBlock pf cap := by rw [hblk]; simp only [hcn]
    have hkf : (BitVec.ofNat 64 ps.length).toNat = ps.length := by rw [BitVec.toNat_ofNat]; omega
    have hkg : (BitVec.ofNat 64 qs.length).toNat = qs.length := by rw [BitVec.toNat_ofNat]; omega
    refine grow_step H (v := ⟨BitVec.ofNat 64 cap, pf⟩) (o := 344) (len := ps.length) (add := qs.length) hgrow hSr hk2 G2.pc.1 G2.reach (stop st2 · G2.reach G2.pc.1) (by omega) (F2 3 (show 3 < 9 by omega)) (F2 4 (show 4 < 9 by omega)) (by rw [hvb]; exact hpf) (by simp only [hcn]; exact hfit)
      (by simp only [hcn]; omega) hfew (j4.trans (fp_eval H rfl 344)) ((congrArg BitVec.toNat j5).trans hkf) ((congrArg BitVec.toNat j6).trans hkg) (congrArg BitVec.toNat j7) (congrArg BitVec.toNat j8) fun st3 σ3 v' hk3 A3 c1 c2 hc' hsz hal hby ↦ ?_
    rw [hvb] at hk3 A3
    rw [hblk] at hk3
    have hc0 : v'.cap.toNat ≠ 0 := by omega
    have hnew : (v'.ptr, 40 * v'.cap.toNat) ∈ prodBlock v'.ptr v'.cap.toNat ++ own.filter (· ∉ prodBlock pf cap) := List.mem_append_left _ (mem hc0)
    have hpb' : ∀ b ∈ prodBlock pb qs.length, b ∈ own.filter (· ∉ prodBlock pf cap) := fun d hd ↦ List.mem_filter.mpr ⟨hpb d hd, by simpa using fun hx ↦ hne d hx hd⟩
    have hkg0 : qs.length ≠ 0 := by omega
    obtain ⟨-, wn, n0, -, -, -⟩ := own_live hk3 hnew
    have wn : v'.ptr.toNat + 40 * v'.cap.toNat ≤ 2 ^ 64 := wn
    have same02 : OwnSame own st.data.dmem st2.data.dmem := fun d hd q hq ↦ (same2 d hd q hq).trans (same1 d hd q hq)
    have mapf : Mapped st2.data.dmem pf (40 * ps.length) := fun i hi ↦ by
      have h1 := (own_live hk2 (hpf _ (mem (q := pf) (show cap ≠ 0 by omega)))).1
      exact h1 i (by simp only; omega)
    have P3 : ProdsAt st3.data.dmem v'.ptr ps := by
      refine prodsAt_moved P (by unfold NoWrap; omega) fun i hi ↦ (copied_get mapf hby i hi).trans ?_
      exact same02 _ (hpf _ (mem (q := pf) (show cap ≠ 0 by omega))) _ (inRange_lt' (by simp only; omega))
    have Q3 : ProdsAt st3.data.dmem pb qs := ProverAsm.Bus.X64.Sret.prodsAt_congr Q fun i hi ↦ (A3.blocks _ (hpb' _ (mem hkg0)) _ (inRange_lt' hi)).trans (same02 _ (hpb _ (mem hkg0)) _ (inRange_lt' hi))
    have keep3 : ∀ i < 9, i ≠ 3 → i ≠ 4 → WordAt st3.data.dmem (fr m0 (320 + 8 * i)) 8 ((formWords n ca cap pf ps.length (cf + c)).getD i 0).toNat := fun i hi h3 h4 ↦
      A3.frame.word (by interval_cases i <;> first | rfl | exact absurd rfl h3 | exact absurd rfl h4) (by omega) (F2 i hi)
    have F3 : FrWords m0 st3.data.dmem 320 (formWords n ca v'.cap.toNat v'.ptr ps.length (cf + c)) :=
      frWords_nine (keep3 0 (by omega) (by omega) (by omega)) (keep3 1 (by omega) (by omega) (by omega)) (keep3 2 (by omega) (by omega) (by omega)) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact c1) c2
        (keep3 5 (by omega) (by omega) (by omega)) (keep3 6 (by omega) (by omega) (by omega)) (keep3 7 (by omega) (by omega) (by omega)) (keep3 8 (by omega) (by omega) (by omega))
    have w3' : WordAt st3.data.dmem (fr m0 192) 8 pb.toNat := A3.frame.word rfl (by omega) w2'
    have sv := A3.regs
    have hpc3 := A3.pc.trans G2.pc.2
    refine go H hpl hk3 (okGrown b) (cr.ghosts 0 (BitVec.ofNat 64 ps.length) v'.ptr pb 0 0 0 0 0 (gotAddr "memcpy") (gotAddr "free")) 0 (by cases b <;> decide) rfl hpc3
      (fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact got_seen H hk3 sym_memcpy
        · rw [List.mem_singleton.mp hr]; exact got_seen H hk3 sym_free)
      (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hapart, List.pairwise_singleton _ _⟩) (.inl rfl) A3.reach
      ⟨(sv .r15 rfl).trans j1, (sv .rbp rfl).trans j2, (sv .r12 rfl).trans j3, trivial⟩ ⟨F3 5 (show 5 < 9 by omega), F3 4 (show 4 < 9 by omega), w3', got_word H hk3 sym_memcpy, got_word H hk3 sym_free, trivial⟩ rfl ⟨rfl, rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩
      (by cases b <;> decide) ⟨fun st4 G4 hk4 ↦ ?_, trivial⟩
    have same4 := G4.held H hk3 rfl
    have F4 := F3.keep G4.frame rfl (by show 320 + 72 ≤ 2888; omega)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := G4.regs
    refine copy_at H hcpy hSr hk4 G4.pc.1 G4.pc.2 G4.reach ⟨q1, q2, q5, q3, q6.trans (fp_eval H rfl 1344), q4⟩ (q7.trans (end_eval rfl rfl)) q8 (q9.trans (five_eval rfl)) hkg0 hc' hsz hnew (List.mem_append_right _ (hpb' _ (mem hkg0))) (fun e ↦ ?_) F4
      (ProverAsm.Bus.X64.Sret.prodsAt_congr P3 fun i hi ↦ same4 _ hnew _ (inRange_lt' (by simp only; omega))) (ProverAsm.Bus.X64.Sret.prodsAt_congr Q3 fun i hi ↦ same4 _ (List.mem_append_right _ (hpb' _ (mem hkg0))) _ (inRange_lt' hi)) fun st5 h5 hk5 R5 F5 P5 fr5 own5 re5 ↦ ?_
    · have := (List.nodup_append.mp (own_nodup hk3)).2.2 _ (mem hc0) _ (hpb' _ (mem hkg0))
      exact this e
    · refine cont st5 σ3 _ _ h5 hk5 R5 F5 P5 hc' hsz ⟨n0, hal⟩ ((G.frame.trans (G2.frame.trans (A3.frame.trans (G4.frame.trans fr5)))).mono rfl) (fun d hd q hq ↦ ?_) re5
      have hd' : d ∈ (prodBlock v'.ptr v'.cap.toNat ++ own.filter (· ∉ prodBlock pf cap)).filter (· ∉ [(v'.ptr, 40 * v'.cap.toNat)]) := by
        refine List.mem_filter.mpr ⟨List.mem_append_right _ hd, ?_⟩
        have := (List.nodup_append.mp (own_nodup hk3)).2.2 _ (mem hc0) _ hd
        simpa using fun e ↦ this e.symm
      exact (own5 d hd' q hq).trans ((same4 d (List.mem_append_right _ hd) q hq).trans ((A3.blocks d hd q hq).trans (same02 d (List.mem_filter.mp hd).1 q hq)))
  -- room, and nothing to copy
  · have hroom := (not_congr (full (i := len0 b) rfl rfl hlen G.conds.2.1)).mp Bool.false_ne_true
    have hz : qs.length = 0 := (nat_eq (y := 0) (by omega) (by omega)).mp ((isZ_iff G.conds.1).mp rfl)
    have same1 := G.held H h rfl
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := G.regs
    refine cont st1 σ' cap pf G.pc (sub hk) ⟨g1, g2, g5, g3, g6.trans (fp_eval H rfl 1344), g4.trans hlen⟩ (words (fun _ ↦ rfl) G.frame G.words) ?_ (by omega) hcap hptr (G.frame.mono rfl) (fun d hd ↦ same1 d (List.mem_filter.mp hd).1) G.reach
    rw [List.eq_nil_of_length_eq_zero hz, List.append_nil]
    by_cases h0 : cap = 0
    · exact ⟨P.1, fun i hi ↦ by omega⟩
    · exact ProverAsm.Bus.X64.Sret.prodsAt_congr P fun i hi ↦ same1 _ (hpf _ (mem h0)) _ (inRange_lt' (by simp only; omega))
  -- room, and the copy
  · have hroom := (not_congr (full (i := len0 b) rfl rfl hlen G.conds.2.1)).mp Bool.false_ne_true
    have hz : qs.length ≠ 0 := fun hz ↦ absurd ((isZ_iff G.conds.1).mpr (show BitVec.ofNat 64 qs.length = 0 by rw [hz]; rfl)) (by decide)
    have same1 := G.held H h rfl
    have h0 : cap ≠ 0 := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := G.regs
    refine copy_at H hcpy hSr hk G.pc.1 G.pc.2 G.reach ⟨g1, g2, g5, g3, g6.trans (fp_eval H rfl 1344), g4.trans hlen⟩ (g7.trans (end_eval rfl hlen)) g8 (g9.trans (five_eval rfl)) hz (by omega) hcap (hpf _ (mem h0)) (hpb _ (mem hz)) (fun e ↦ hne _ (mem h0) (e ▸ mem hz))
      (words (fun _ ↦ rfl) (G.frame.mono rfl) G.words) (ProverAsm.Bus.X64.Sret.prodsAt_congr P fun i hi ↦ same1 _ (hpf _ (mem h0)) _ (inRange_lt' (by simp only; omega)))
      (ProverAsm.Bus.X64.Sret.prodsAt_congr Q fun i hi ↦ same1 _ (hpb _ (mem hz)) _ (inRange_lt' hi)) fun st5 h5 hk5 R5 F5 P5 fr5 own5 re5 ↦ ?_
    refine cont st5 σ' cap pf h5 (sub hk5) R5 F5 P5 (by omega) hcap hptr ((G.frame.trans fr5).mono rfl) (fun d hd q hq ↦ ?_) re5
    have hp : prodBlock pf cap = [(pf, 40 * cap)] := ite_eq_right h0
    rw [hp] at hd
    exact (own5 d hd q hq).trans (same1 d (List.mem_filter.mp hd).1 q hq)

#guard_axioms copy_room

#guard_axioms copy_at

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
