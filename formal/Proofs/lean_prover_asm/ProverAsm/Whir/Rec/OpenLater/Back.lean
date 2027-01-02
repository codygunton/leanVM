module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverX64V3Clmul.Whir.Open.Contract
import ProverAsm.Heavy

/-!
# After `LigeroWitness::open`, and the call of `add_merkle_opening`

- `open_back`: what the body has at the return of `open`, whose result it gave at `3136(%rsp)`: the two new blocks held, the rest as before.
- `add_pre`: what `add_merkle_opening` asks, with the opening's `Vec` in the frame.
- `add_back`: what the body has at its return: the openings' vector in its old block or in a new one.
-/

namespace ProverAsm.Whir.Rec.OpenLater

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (OpenArgs OpenPost AddPre AddPost rowWords)

set_option linter.unusedSectionVars false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

/-- RSP after a return. -/
theorem rsp_ret {F : Nat} {a b c : BitVec 64} (h : b = a - BitVec.ofNat 64 (F + 8)) (h' : c = b + 8#64) : c = a - BitVec.ofNat 64 F := by
  rw [h', h, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
  bv_omega

/-- The bytes that the body may write itself are none that a dispatch may write. -/
theorem mine_disp (H : Home rt S σ T pool wp tb cell sc blocks ps m0) {f : Nat} (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) {q : BitVec 64}
    (hq : Mine S ps own m0 q) (hs : ¬ scratch m Sr q) : ¬ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ by
  obtain ⟨h1, h2, -⟩ := h.mine H hS hq
  rcases h.disp_back hx with hx | hx | hx
  · exact hs hx
  · exact h2 hx
  · exact h1 (h.disp_pool hx)

/-- **At the return of `open`.** -/
theorem open_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) {a : OpenArgs} (hdi : reg m .rdi = fr m0 3136)
    (hsp : rspOf m' = rspOf m + 8#64) (hp : OpenPost rt Sr σ' T pool wp cell { sc with lines := lines' } a m m') :
    ∃ (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (rows : BitVec 64) (capR : Nat) (opening : BitVec 64) (capO : Nat),
      CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' ((rows, 24 * capR) :: (opening, capO) :: own) m' ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [(3136, 3184)] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧
      VecEAt m'.dmem (fr m0 3136) rows (a.qs.flatMap fun q ↦ LeanVM.Protocol.Verifier.extRow (a.word q)) ∧ UsizeAt m'.dmem (fr m0 3136) capR ∧
      VecBytesAt m'.dmem (fr m0 3160) opening capO ((Id.run (buildTreeM (m := Id) keccakF1600 a.N a.word)).openingBytes rowWords a.qs) ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hfr : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  have hr1 := H.rsp
  obtain ⟨σ'', lines'', rows, capR, opening, capO, hD, hSv, hdf, hso, hrows, hcap, hf1, hop, hf2, hne, hoff⟩ := hp
  have hw : NoWrap (fr m0 3136) 48 ∧ (fr m0 3136).toNat = (rspOf m0).toNat - recFrame + 3136 := by
    have e := H.slot_nat hA.wrap (F := recFrame) (by omega) (o := 3136) (by decide)
    have e : (fr m0 3136).toNat = (rspOf m0).toNat - recFrame + 3136 := e
    exact ⟨by unfold NoWrap; rw [e]; omega, e⟩
  rw [hdi] at hso hrows hcap hop
  have hin : ∀ {q}, InRange (fr m0 3136) 48 q → (rspOf m0).toNat - recFrame + 3136 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - recFrame + 3184 := fun hq ↦ by
    rw [inRange_iff hw.1, hw.2] at hq
    omega
  have hmine : ∀ q, InRange (fr m0 3136) 48 q → Mine S ps own m0 q := fun q hq ↦ .inl ⟨H.stk.mpr (by have := hin hq; omega), fun hx ↦ by
    have := (H.pushes hS).mp hx
    have := hin hq
    omega⟩
  have fresh : ∀ {p : BitVec 64} {n : Nat}, FreshD Sr σ' σ'' T lines' m m' p n → (∀ i < T, (p, n) ≠ lineBlock (lines'' i)) →
      (p, n) ∈ σ''.live ∧ (∀ q, InRange p n q → RtMem σ' T lines' m.dmem q ∨ InRegions [] q) ∧ (p, n) ∉ ({ sc with lines := lines'' } : Scratches).blocks T := fun {p n} hf ho ↦ by
    refine ⟨hf.2.1, fun q hq ↦ .inl ?_, fun hx ↦ ?_⟩
    · have := (hf.1.2.2 _ hq).1
      rw [eq_add_off] at this
      rcases this with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact hx
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
      exact ho i (List.mem_range.mp hi) he.symm
  have new : ∀ {p : BitVec 64} {n : Nat}, FreshD Sr σ' σ'' T lines' m m' p n → (p, n) ∉ own := fun {p n} hf hb ↦ by
    rcases hf.2.2 with hx | ⟨i, hi, hx⟩
    · exact hx (h.own.live _ hb)
    · exact h.offLines _ hb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hx.symm⟩)
  have hk := h.dispatch (own' := (rows, 24 * capR) :: (opening, capO) :: own) (f' := recFrame) (old := []) (W := InRange (fr m0 3136) 48) H (by omega) hSr hD
    (fun q hq hm ↦ hSv.2 q (fun hx ↦ hq (.inl hx)) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hso hmine (rsp_ret h.rsp hsp) hdf
    (fun b hb ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (fresh hf1 fun i hi ↦ (hoff i hi).1)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr (fresh hf2 fun i hi ↦ (hoff i hi).2)
        · exact .inl ⟨hb, List.not_mem_nil⟩)
    (List.nodup_cons.mpr ⟨fun hb ↦ (List.mem_cons.mp hb).elim hne (new hf1), List.nodup_cons.mpr ⟨new hf2, own_nodup h.own h.la⟩⟩)
  refine ⟨σ'', lines'', rows, capR, opening, capO, hk, frSame_disp H hA h hSr hso (fun o ho hq ↦ ⟨(3136, 3184), List.mem_singleton.mpr rfl, ?_⟩), fun b hb q hq ↦ ?_, hrows, hcap, ?_, hSv.1⟩
  · have e := H.slot_nat hA.wrap (F := recFrame) (by omega) ho
    have := hin hq
    simp only
    omega
  · have hm : Mine S ps own m0 q ∧ ¬ scratchRet m0 S q := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨.inr (.inl hq), fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩⟩
      · exact ⟨.inr (.inr ⟨b, hb, hq⟩), h.own_stk H hb hq⟩
    refine hso q fun hx ↦ hx.elim (mine_disp H h hS hm.1 fun hx ↦ hm.2 (H.stkR.mpr ?_)) fun hx ↦ hm.2 (H.stkR.mpr ?_)
    · have := (h.callee_stk H hSr).mp hx
      omega
    · have := hin hx
      omega
  · rw [show fr m0 3160 = off (fr m0 3136) 24 from fr_off 3136 24]
    exact hop

/-! ## `add_merkle_opening` -/

section
variable {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {b : PsBufs} {opening : BitVec 64} {capO : Nat} {bytes : List UInt8}

/-- The block of the openings' vector. -/
abbrev vecBlock (b : PsBufs) : BitVec 64 × Nat := (b.openings.1, 24 * b.openings.2)

/-- **What `add_merkle_opening` asks**, with the opening's `Vec` at the word `o` of the frame. -/
theorem add_pre {o : Nat} (hof : o + 72 ≤ recFrame) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hdi : reg m .rdi = ps) (hsi : reg m .rsi = fr m0 o)
    (hps : ProverStateAt m.dmem ps sp proof openings b) (hop : VecBytesAt m.dmem (fr m0 o) opening capO bytes) (hob : (opening, capO) ∈ own) (hb : ∀ x ∈ b.blocks, x ∈ own) (ho : (opening, capO) ∉ b.blocks)
    (hn : (b.blocks.map (·.1)).Nodup) (hl : openings.length < 2 ^ 51) : AddPre rt Sr σ' sp proof openings b opening capO bytes m := by
  have hfr : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  have h8 : 8 ≤ recFrame + 8 := by omega
  have hr1 := H.rsp
  have e : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := H.slot_nat hA.wrap (F := recFrame) (by omega) (o := o) (by omega)
  have hw : NoWrap (fr m0 o) 24 := by unfold NoWrap; rw [e]; omega
  have hpsw := (H.regs _ List.mem_cons_self).1
  have hstk : ∀ q, InRange (fr m0 o) 24 q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by rw [inRange_iff hw, e] at hq; omega)
  have hlent : Lent S Sr ps own m0 m [(ps, proverStateBytes), (fr m0 o, 24)] := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hpsw.1, fun q hq ↦ ⟨.inr (.inl hq), fun hx ↦ H.stk_blocks (stk_ret H (h.callee_ret H h8 hSr hx)) ⟨_, List.mem_cons_self, hq⟩⟩⟩
    · refine ⟨hw, fun q hq ↦ ⟨.inl ⟨H.stk.mpr ?_, fun hx ↦ ?_⟩, fun hx ↦ ?_⟩⟩
      · rw [inRange_iff hw, e] at hq
        omega
      · have := (H.pushes hS).mp hx
        rw [inRange_iff hw, e] at hq
        omega
      · have hrm : (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [h.rsp, H.sub (by omega)]
        have hbase : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
          rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hrm]
        unfold scratchRet at hx
        rw [inRange_iff (by rw [hbase]; omega), hbase] at hx
        rw [inRange_iff hw, e] at hq
        omega
  have pos : ∀ {x : BitVec 64 × Nat}, x ∈ b.proof :: vecBlock b :: b.each → 0 < x.2 → x ∈ b.blocks := fun hx h0 ↦ List.mem_filter.mpr ⟨hx, decide_eq_true h0⟩
  have hbn : b.blocks.Nodup := List.Nodup.of_map _ hn
  refine ⟨h.rtPre H h8 hSr, h.rule H (by decide) (by omega), by rw [hdi]; exact hps, by rw [hsi]; exact hop, ?_, fun x hx h0 ↦ ?_, ?_, hl⟩
  · rw [hdi, hsi]
    refine hlent.regions H h hS h8 hSr (fun r hr h0 ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd h0 (Nat.succ_ne_zero 287)
      · exact absurd h0 (Nat.succ_ne_zero 23)
    · rw [List.mem_singleton] at hr
      subst hr
      exact Fragment.apart_of_disjoint (Nat.succ_pos 287) (Nat.succ_pos 23) hpsw.1 hw fun q hq hq' ↦ H.stk_blocks (hstk q hq') ⟨_, List.mem_cons_self, hq⟩
  · have hxo : x ∈ own := (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hob) fun hx ↦ hb _ (pos hx h0)
    have hxw : NoWrap x.1 x.2 := (h.la.2.2 _ (h.own.live _ hxo)).2.1
    rw [hdi, hsi]
    exact ⟨h.own.live _ hxo, offStack_of H h h8 hSr hxw (fun q hq hx ↦ h.own_stk H hxo hq (stk_ret H (h.callee_ret H h8 hSr hx))) (by omega),
      Fragment.apart_of_disjoint h0 (Nat.succ_pos 287) hxw hpsw.1 fun q hq hq' ↦ h.own_ps H hxo hq hq',
      Fragment.apart_of_disjoint h0 (Nat.succ_pos 23) hxw hw fun q hq hq' ↦ h.own_stk H hxo hq (hstk q hq')⟩
  · by_cases h0 : b.openings.2 = 0
    · refine List.forall_iff_forall_mem.mpr fun x _ hx he ↦ ?_
      rw [he] at hx
      have hx : 0 < 24 * b.openings.2 := hx
      omega
    have hv : vecBlock b ∈ b.blocks := pos (List.mem_cons_of_mem _ List.mem_cons_self) (by show 0 < 24 * b.openings.2; omega)
    have hne : b.blocks = [b.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock b :: b.each.filter fun r ↦ 0 < r.2 := by
      unfold PsBufs.blocks
      rw [show b.proof :: vecBlock b :: b.each = [b.proof] ++ vecBlock b :: b.each from rfl, List.filter_append, List.filter_cons_of_pos (a := vecBlock b) (by show decide (0 < 24 * b.openings.2) = true; exact decide_eq_true (by omega))]
    rw [hne, List.nodup_append] at hbn
    obtain ⟨-, h2, h3⟩ := hbn
    rw [List.nodup_cons] at h2
    refine List.forall_iff_forall_mem.mpr fun x hx h0 he ↦ ?_
    subst he
    rcases List.mem_cons.mp hx with hx | hx
    · exact h3 _ (List.mem_filter.mpr ⟨List.mem_singleton.mpr hx, decide_eq_true h0⟩) _ List.mem_cons_self rfl
    · rcases List.mem_cons.mp hx with hx | hx
      · exact ho (hx ▸ hv)
      · exact h2.1 (List.mem_filter.mpr ⟨hx, decide_eq_true h0⟩)

/-- **At the return of `add_merkle_opening`.** `mid`: the held blocks without the openings' old vector, which has no block where it was empty. -/
theorem add_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hdi : reg m .rdi = ps) (hsp : rspOf m' = rspOf m + 8#64)
    (hv : vecBlock b ∈ own ∨ b.openings.2 = 0) (hp : AddPost rt Sr σ' sp proof openings b opening capO bytes m m') : ∃ (σ'' : RtState) (v : BitVec 64 × Nat), let mid := own.filter fun x ↦ x ≠ vecBlock b
      CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines' ((v.1, 24 * v.2) :: mid) m' ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [] m.dmem m'.dmem ∧ OwnSame mid m.dmem m'.dmem ∧ ProverStateAt m'.dmem ps sp proof (openings ++ [bytes]) ⟨b.proof, v, b.each ++ [(opening, capO)]⟩ ∧
      (v = b.openings ∨ (v.1, 24 * v.2) ∉ own) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hfr : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  obtain ⟨σ'', v, hR, hno, hps, hvl, hsw, hmv, hdf⟩ := hp
  rw [hdi] at hR hno hps
  have h264 : ∀ {q}, InRange (off ps 264) 24 q → InRange ps proverStateBytes q := fun {q} hq ↦ by
    have := inRange_lt' (a := ps) (n := 288) (i := 264 + (q - off ps 264).toNat) (by have : (q - off ps 264).toNat < 24 := hq; omega)
    have e : ps + BitVec.ofNat 64 (264 + (q - off ps 264).toNat) = q := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact eq_add_off
    rwa [e] at this
  have hvo : ∀ {q}, InRange b.openings.1 (24 * b.openings.2) q → vecBlock b ∈ own := fun {q} hq ↦ hv.resolve_right fun h0 ↦ by
    rw [h0] at hq
    exact absurd hq (Nat.not_lt_zero _)
  have hmem : ∀ {x : BitVec 64 × Nat}, x ∈ own.filter (fun x ↦ x ≠ vecBlock b) ↔ x ∈ own ∧ x ≠ vecBlock b := by simp
  have hnew : v = b.openings ∨ (v.1, 24 * v.2) ∉ own := by
    rcases hmv with hmv | hmv
    · exact .inl hmv
    · refine Classical.or_iff_not_imp_right.mpr fun hx ↦ ?_
      have hx := Classical.not_not.mp hx
      have hq := inRange_self (a := v.1) (h.la.2.2 _ (h.own.live _ hx)).2.2.2.2.1
      have h1 := (hmv.2.2 _ hq).1
      rw [eq_add_off] at h1
      rcases h1 with h1 | h1 | h1
      · exact absurd (.inl h1) (h.own_rt hx hq)
      · exact absurd (.inr (.inl h1)) (h.own_rt hx hq)
      · have he := live_eq h.la (h.own.live _ hx) (h.own.live _ (hvo h1)) hq h1
        obtain ⟨h2, h3⟩ := Prod.mk.inj he
        exact Prod.ext h2 (Nat.eq_of_mul_eq_mul_left (by decide) h3)
  refine ⟨σ'', v, ?_, frSame_rt H hA h hSr hR fun o ho hx ↦ ?_, ownSame_rt H h (by omega) hSr hR (fun x hx ↦ (hmem.mp hx).1) fun x hx q hq hx' ↦ ?_, hps, hnew, hR.1.1⟩
  · refine h.rtCall (old := [vecBlock b]) (new := [(v.1, 24 * v.2)]) H (by omega) hSr hR (rsp_ret h.rsp hsp) hdf hsw (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hv.imp_right fun h0 ↦ by show 24 * b.openings.2 = 0; omega) (fun q hq ↦ ?_) (fun q hq ho ↦ ?_)
      (fun q hq ↦ ⟨_, List.mem_singleton.mpr rfl, hq⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · exact hq.elim (fun hq ↦ .inr (.inl (h264 hq))) fun hq ↦ .inr (.inr ⟨_, hvo hq, hq⟩)
    · exact hq.elim (fun hq ↦ absurd ho (hno q hq)) fun hq ↦ ⟨_, List.mem_singleton.mpr rfl, hq⟩
    · rw [List.mem_singleton] at hx
      subst hx
      rcases hmv with hmv | hmv
      · by_cases h0 : b.openings.2 = 0
        · refine .inr fun q hq ↦ ?_
          rw [hmv, h0] at hq
          exact absurd hq (Nat.not_lt_zero _)
        · exact .inl (hmv ▸ hv.resolve_right h0)
      · refine .inr fun q hq ↦ ?_
        have := (hmv.2.2 _ hq).1
        rw [eq_add_off] at this
        exact this.imp_right fun h ↦ h.imp_right fun h ↦ ⟨_, List.mem_singleton.mpr rfl, h⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (List.mem_singleton.mpr rfl)
      · exact .inl ⟨(hmem.mp hx).1, fun hx' ↦ (hmem.mp hx).2 (List.mem_singleton.mp hx')⟩
    · refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, (own_nodup h.own h.la).filter _⟩
      rcases hnew with hn | hn
      · exact (hmem.mp hx).2 (by rw [hn])
      · exact hn (hmem.mp hx).1
  · exfalso
    have hst := (slot_cases H hA (F := recFrame) (by omega) ho).1
    rcases hx with hx | hx
    · exact hst.2.2 ⟨_, List.mem_cons_self, h264 hx⟩
    · exact (h.own_src (hvo hx) hx).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  · rcases hx' with hx' | hx'
    · exact h.own_ps H (hmem.mp hx).1 hq (h264 hx')
    · exact (hmem.mp hx).2 (live_eq h.la (h.own.live _ (hmem.mp hx).1) (h.own.live _ (hvo hx')) hq hx')

end

end

end ProverAsm.Whir.Rec.OpenLater
