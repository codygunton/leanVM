module

public import ProverAsm.Whir.Open.Calls.GrowCopies
public import ProverAsm.Whir.Open.Terms.Change
public import ProverX64V3Clmul.BitFold.Spec
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# `BitFold::new` of the ring's weights (x86-64)

`go_fold`: a call of `BitFold::new` with a place of the frame for the result. It returns with two new blocks, which the body takes: the tables' and the nibbles'. Or the run ends at a refused allocation.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.BitFold (NewPre NewPost newLabel newStack entryBytes outBytes chunkCounts nullCalls new_ends_out)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k kb : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)}
  {s0 c : MachineState} {calls : List LibSite} {R : MachineState → Prop}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

omit [Host] in
theorem fold_label : newLabel ∈ (((callsIn ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length).filterMap (·.2)).filter
    fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup := by decide +kernel

/-- Each of its refused allocations ends at a named exit. -/
theorem fold_abort {st : MachineState} (h : ClaimNull (nullCalls kb) st) : ProverX64V3Clmul.Runtime.AllocAbort st := by
  obtain ⟨s, hs, _, _, _, _, he, _⟩ := h
  simp only [nullCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact .of_raw he.1 he.2.1 he.2.2

/-- **`BitFold::new`** of the weights `ws`, which are at the start of the held block `b`; the result goes to the 56 bytes at `o`. `N` and `t`: the blocks of the nibbles and of the tables. -/
theorem go_fold {o : Nat} {b : BitVec 64 × Nat} {ws : List E} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hp : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr)
    (hSr : newStack Sr + (openFrame + 8) ≤ S) (ho : o + 56 + 48 ≤ openFrame) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hL : keepsAll (L ++ [(o, o + 56)]) = true) (hk : keepsWords (L ++ [(o, o + 56)]) more' = true)
    (hs : ∀ w ∈ more', w ∈ more) (hb : b ∈ own) (hw : 24 * ws.length ≤ b.2) (hws : EsAt c.data.dmem b.1 ws) (hrow : ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ chunkCounts)
    (hpc : c.pc = Kraken.label! newLabel) (hdi : reg c.data .rdi = ofr m0 o) (hsi : reg c.data .rsi = b.1) (hdx : (reg c.data .rdx).toNat = ws.length) (hr : Reaches s0 c)
    (cont : ∀ r σ2 t N, r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Reaches s0 r → Same m0 a.ps (L ++ [(o, o + 56)]) own m.dmem r.data.dmem → Same m0 a.ps [(o, o + 56)] own c.data.dmem r.data.dmem → t.toNat % 8 = 0 →
      (UsizeAt r.data.dmem (ofr m0 o) (ws.length / 8) ∧ UsizeAt r.data.dmem (off (ofr m0 o) 8) t.toNat ∧ UsizeAt r.data.dmem (off (ofr m0 o) 16) (ws.length / 8) ∧ UsizeAt r.data.dmem (off (ofr m0 o) 24) (24 * (ws.length / 8)) ∧
        UsizeAt r.data.dmem (off (ofr m0 o) 32) N.toNat ∧ UsizeAt r.data.dmem (off (ofr m0 o) 40) (24 * (ws.length / 8)) ∧ UsizeAt r.data.dmem (off (ofr m0 o) 48) (ws.length / 8)) →
      (∀ j < ws.length / 8, ∀ v < 259, BytesAt r.data.dmem (off t (ProverX64V3Clmul.BitFold.tableBytes * j + 24 * v)) (((ProverAsm.Mle.bitFoldNew ws.toArray).tables j v).toBytes)) →
      (∀ e < 24 * (ws.length / 8), ∀ h < 2, ∀ i < 32, r.data.dmem.get? (off N (entryBytes * e + 32 * h + i)) = some ((ProverAsm.Mle.bitFoldNew ws.toArray).nibbles e h i)) →
      Built' σ2 ((N, entryBytes * (24 * (ws.length / 8))) :: (t, ProverX64V3Clmul.BitFold.tableBytes * (ws.length / 8)) :: own) ((N, entryBytes * (24 * (ws.length / 8))) :: (t, ProverX64V3Clmul.BitFold.tableBytes * (ws.length / 8)) :: x) Te F more' r.data → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R c := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨hk1, hs1⟩ := hc
  have H := E.home
  have h1 := H.rsp
  have hpos : 0 < ws.length := by
    rcases Nat.eq_zero_or_pos ws.length with h0 | h0
    · rw [h0] at hrow
      exact absurd hrow.2 (by decide)
    · exact h0
  obtain ⟨sl, sl2⟩ := slot_lent H hk1 (by omega) hSr (o := o) (k := 56) ho
  have bl := block_lent H hk1 (by omega) hSr hb (o := 0) (k := 24 * ws.length) (by omega)
  rw [off_zero] at bl
  have hms := List.mem_singleton_self (ofr m0 o, 56)
  have hmap : ∀ q, InRange (ofr m0 o) 56 q → (c.data.dmem.get? q).isSome := fun q hq ↦ hk1.stk_map H (sl2 q hq)
  have hmine : ∀ q, InRange (ofr m0 o) 56 q → ¬ RtMem σ' T lines c.data.dmem q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := fun q hq ↦
    let h := hk1.mine H (by omega) ((sl _ hms).2 q hq).1
    ⟨h.2.1, h.2.2.1⟩
  have offs : ∀ {p : BitVec 64} {n : Nat}, 0 < n → Lent S (newStack Sr) a.ps own m0 c.data [(p, n)] → ProverX64V3Clmul.BitFold.OffStack σ' c.data (newStack Sr) p n := fun {p n} h0 h ↦ by
    obtain ⟨h2, h3⟩ := h _ (List.mem_singleton_self _)
    have h4 := offStack_of H hk1 (by omega) hSr h2 (fun q hq ↦ (h3 q hq).2) fun h ↦ absurd h (by omega)
    exact ⟨h2, h4.2, fun i hi hx ↦ (hk1.mine H (by omega) (h3 _ (inRange_lt' hi)).1).2.1 (.inl hx)⟩
  have hP : NewPre rt Sr σ' ws c.data := by
    refine ⟨hk1.rtPre H (by omega) hSr, hk1.df, (hk1.rule H (by decide) (by omega)).1, hdx, hsi ▸ hws.2, hsi ▸ offs (by omega) bl, ?_, hdi ▸ offs (by decide) sl, ?_, ?_⟩
    · rw [hdi]
      exact fun i hi ↦ hmap _ (inRange_lt' hi)
    · rw [hdi]
      exact fun l hl i hi hq ↦ (hmine _ hq).2 l hl i hi rfl
    · rw [hdi, hsi]
      exact Fragment.apart_of_disjoint (by decide) (by omega) (sl _ hms).1 (bl _ (List.mem_singleton_self _)).1 fun q hq hq' ↦ hk1.own_stk H hb (Nat.lt_of_lt_of_le hq' hw) (sl2 q hq)
  refine (eventually_reaches (show Eventually (step1 Host.exe) _ c from hpc ▸ new_ends_out hp hmal hset hcpy hP)).bind fun r ⟨hx, hr'⟩ ↦ ?_
  rcases hx with ⟨hpc2, hsp, hQ⟩ | ⟨-, hx⟩ | hx
  · obtain ⟨-, -, hdf, σ2, t, N, hR, hno, hta, hT, hN, hlv, hws2, ht, hn⟩ := hQ
    rw [hdi] at hR hws2
    generalize hnc : ws.length / 8 = nc at hT hN hlv hws2 ht hn cont
    have hnc0 : 0 < nc := by omega
    have hsp' : rspOf r.data = rspOf m0 - BitVec.ofNat 64 openFrame := by
      rw [hsp, hk1.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _
    have src : ∀ {p : BitVec 64} {n : Nat}, Handed (newStack Sr) σ' σ2 (fun _ ↦ False) c.data r.data p n → ∀ q, InRange p n q → σ'.own q ∨ (c.data.dmem.get? q).isNone := fun {p n} h q hq ↦ by
      have e : q = p + BitVec.ofNat 64 (q - p).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact (h.2.2 _ hq).1.imp_right fun h ↦ h.elim id False.elim
    have new : ∀ {p : BitVec 64} {n : Nat}, 0 < n → Handed (newStack Sr) σ' σ2 (fun _ ↦ False) c.data r.data p n → (p, n) ∉ own := fun {p n} h0 h hx ↦ by
      have hq := inRange_self (a := p) h0
      exact hk1.own_rt hx hq ((src h p hq).imp id .inl)
    have hn1 := new (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hnc0)) hN
    have hn2 := new (Nat.mul_pos (by decide) hnc0) hT
    have hn3 : (N, entryBytes * (24 * nc)) ≠ (t, ProverX64V3Clmul.BitFold.tableBytes * nc) := fun he ↦ by
      have h2 := hR.2.2.1.2.1
      unfold LiveDisjoint at h2
      rw [hlv] at h2
      have h3 := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
      have e1 := (Prod.mk.inj he).1
      have e2 := (Prod.mk.inj he).2
      unfold Apart at h3
      simp only [← e1, ← e2] at h3
      have : 0 < entryBytes * (24 * nc) := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hnc0)
      omega
    have hnd : ((N, entryBytes * (24 * nc)) :: (t, ProverX64V3Clmul.BitFold.tableBytes * nc) :: own).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (List.mem_cons.mp h).elim hn3 hn1, List.nodup_cons.mpr ⟨hn2, own_nodup hk1⟩⟩
    have hk2 := hk1.rtCall (old := []) (new := [(N, entryBytes * (24 * nc)), (t, ProverX64V3Clmul.BitFold.tableBytes * nc)]) H (by omega) hSr hR hsp' hdf (fun b ↦ by rw [hlv]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]; tauto)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ ((sl _ hms).2 q hq).1) (fun q hq hx ↦ ((hno q hx).elim (fun h ↦ (hmine q hq).1 (.inl h)) fun h ↦ by rw [Option.isNone_iff_eq_none] at h; have := hmap q hq; rw [h] at this; cases this).elim) (fun _ h ↦ h.elim)
      (fun b hb ↦ .inr fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact (src hN q hq).imp_right .inl
        · exact (src hT q hq).imp_right .inl)
      (own' := (N, entryBytes * (24 * nc)) :: (t, ProverX64V3Clmul.BitFold.tableBytes * nc) :: own) (fun b hb ↦ by
        simp only [List.mem_cons] at hb ⊢
        rcases hb with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl ⟨h, List.not_mem_nil⟩) hnd
    have hsp2 := spot_slot (o := o) (k := 56) (old := []) H E.args hk1 (by omega) hSr (fun _ h ↦ absurd h List.not_mem_nil) ho
    have hS2 : Same m0 a.ps [(o, o + 56)] own c.data.dmem r.data.dmem :=
      ⟨frSame_rt H E.args hk1 hSr hR fun o' ho' hq ↦ hsp2.fr o' ho' hq, ownSame_rt H hk1 (by omega) hSr hR (fun _ h ↦ h) fun b hb q hq hg ↦ hk1.own_stk H hb hq (sl2 q hg),
        ps_rt_same H hk1 hSr hR fun q hq hg ↦ H.stk_blocks (sl2 q hg) ⟨_, List.mem_cons_self, hq⟩⟩
    have hS := hs1.trans hS2 fun _ h ↦ h
    have hxo : ∀ b ∈ x, b ∈ own := fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)
    refine cont r σ2 t N hpc2 hR.1.1 (hr.trans hr') hS hS2 hta hws2 ht hn (B.quiet hk2 ⟨hS.frame, hS.held.sub fun b hb ↦ (List.mem_filter.mp hb).1, hS.state⟩ hL (fun b hb _ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) (fun b hb ↦ ?_) ?_ (fun b hb ↦ ?_)
      (hS.words hk fun w hw ↦ B.mid.more w (hs w hw)))
    · simp only [List.mem_cons] at hb ⊢
      exact hb.imp_right (·.imp_right (hxo b))
    · exact List.nodup_cons.mpr ⟨fun h ↦ (List.mem_cons.mp h).elim hn3 fun h ↦ hn1 (hxo _ h), List.nodup_cons.mpr ⟨fun h ↦ hn2 (hxo _ h), (List.nodup_append.mp B.busy_nodup).1⟩⟩
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | h
      · exact .inr hn1
      · exact .inr hn2
      · exact .inl h
  · exact absurd hrow hx
  · exact .done _ (stop r (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub fold_label) hr hpc ⟨hr', fold_abort hx⟩))

end

#guard_axioms go_fold

end ProverAsm.Whir.Open.RingTerms
