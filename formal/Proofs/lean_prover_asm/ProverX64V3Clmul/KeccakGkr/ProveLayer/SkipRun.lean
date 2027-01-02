module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipPool
import ProverAsm.Heavy

/-!
# The dispatch of `skip_sums` in `prove_layer`, `2557` to `2689` (x86-64)

- `skip_inl`: the path on which the site calls the closure itself, with the end of the pool's path (`SkipEnd`);
- `skip_site`: both paths: a stop at a refused allocation of the closure, or the workers' slots and their totals;
- `SkipEnd.cut`: the run at `2689` holds the slots' blocks.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat wBytes
open ProverX64V3Clmul.KeccakGkr.Prove (used_shared eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.KeccakGkr.Skip hiding skip_dispatch eq_add_of_inRange
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock witFrame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

/-- Two different live blocks are apart. -/
theorem live_apart {σ : RtState} {d : DataMem} (h : LiveApart σ d) {a b : Region} (ha : a ∈ σ.live) (hb : b ∈ σ.live) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp h.2.1
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact hp i j hi hj hij
  · exact absurd rfl hne
  · exact (hp j i hj hi hij).symm

section
variable [Host] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σ0 σc σ' : RtState} {st st1 : MachineState} {k kJ kL S S' lg : Nat} {V : WitV}
  {X : BitVec 64 → Prop} {W R g p : BitVec 64} {M : SkipModel} {m0 d : MachineData} {K : DispSite} {Bf : BitVec 64 → Prop}

/-- **A dispatch's end by the inline path**, with any number of threads: `hI` is the dispatcher's context there, `hs` what the pool's words say. -/
theorem SiteEnd.of_inl (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d) {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (E : AtDoneK K k c.dc σc lines Bf Val d σ' lines' st) (hI : HeadInv K c.dc σ' lines' st.data)
    (hs : 2 ≤ c.X.T → (∀ q, σ'.own q → RtMem σc c.X.T lines d.dmem q) → (∀ i < c.X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σc c.X.T lines d.dmem q) →
      SameThreads σc σ' → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ' lines' st.data.dmem) :
    SiteEnd K c σc lines Bf d σ' lines' st.data ∧ (∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d.dmem q) := by
  obtain ⟨m, m', -, -, F⟩ := E.eff
  obtain ⟨s1, s2, s3, -, s5, s6, s7⟩ := F.step
  have hm0 : ∀ {q}, RtMem σc c.X.T lines m.dmem q → RtMem σc c.X.T lines d.dmem q := fun {q} hq ↦ hq.imp_right fun hq ↦ hq.imp_left fun hq ↦ by
    cases hx : d.dmem.get? q with
    | none => rfl
    | some v => exact absurd hq (not_isNone_of_isSome (F.k1 q (by rw [hx]; rfl)))
  have h1 := fun q (hq : σ'.own q) ↦ hm0 (s5 q hq)
  have h2 := fun i (hi : i < c.X.T) q hq ↦ hm0 (s3 i hi q hq)
  exact ⟨⟨E.rsp, E.df, E.same.1, fun q hq ↦ E.same.2 q fun h ↦ hq (h.imp_right fun h ↦ h.imp_right .inr), F.it, h1, h2, s7, hI.tls, hI.rt, fun q hq _ ↦ hho _ _ hI.rt q hq,
    fun hT ↦ ⟨hs hT h1 h2 s7, .of_pre (hI.pool hT)⟩⟩, fun b hb hn q hq ↦ hm0 (s6 b hb hn q hq)⟩

/-- **The dispatch where the site calls the closure itself**: a stop at a refused allocation, or the dispatch's end. -/
theorem skip_inl (hp : Placed ProverProveLayer.code k) (L : SkipJobLib c kJ kL S S') (H0 : SkipStart c.dc X M (WitAt c.wit V) (WitFp c.wit V) W R c.wit g lg σ0 lines m0)
    (A : AtStart k c.dc X M (WitAt c.wit V) (WitFp c.wit V) W R c.wit g σ0 lines m0 p σc st) (H : SkipAt k c M V W R g p lines bl sp' pf' pv σc st) (h : AtInl skipK k c.dc skipRs st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ SkipStop kJ s ∨ ∃ σ' lines' pl tv, SkipEnd k c M p σc lines st.data σ' lines' pl tv s) st1 := by
  have hh := A.head
  have hs := A.site
  have hSi : S + 8 ≤ c.dc.S := by have := L.stack; omega
  have hrun := closure1_run_placed (rt := c.rt) (S := S) (tbs := c.X.tbs) (off := c.X.off) (E := skipE c.dc p W R c.wit g) (M := M) (vt := addrOf skipK.vt) L.code L.layer L.room L.contracts L.call rfl V H.blocks H.has
    (fun _ ↦ False) fun _ _ ↦ True
  refine (inl_done skipD skipI hp hh hs.slotsOff hSi (PreI := fun σ lines m ↦ RtAt c.rt σ m.dmem ∧ SkipPre (skipE c.dc p W R c.wit g) M (WitAt c.wit V) (WitFp c.wit V) (fun _ ↦ False) c.X.T c.X.tbs c.X.off S σ lines m)
    (tramp_closure1 hs.env hs.cell hs.threads hs.tasks hh.nLt hrun) (fun _ ht ↦ hs.pre (witFrame c.wit V) hh.inv hSi ht.rsp ht.keep) (fun h0 ↦ ⟨rfl, .inl ⟨h0, rfl, rfl⟩⟩) h).mono fun s h ↦ h.imp_right fun ⟨σ', lines', D⟩ ↦ ?_
  obtain ⟨rfl, pl, tv, N⟩ := mid_of_done H0 A D
  have hMT : M.T = c.X.T := hs.threads
  have hI := hh.inv
  obtain ⟨E, hborn⟩ := SiteEnd.of_inl L.hole D N.head fun hT h1 h2 h3 ↦ by
    have p0 := hI.pool hT
    have p3 := N.head.pool hT
    refine .of_agree (fun x hn hm ↦ D.same.1 x (fun h ↦ hn (.inl h)) hm) (fun x hx ↦ .inl (h1 x hx)) (fun w hw x hx ↦ .inl (h2 w hw x hx)) h3 (ProverX64V3Clmul.Runtime.PoolAt.array p0.pool).2 (fun x hx ↦ ?_) fun x ⟨i, h0, hi, hx⟩ ↦ ?_
    · rcases hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
        exact (WordAt.byte (ProverX64V3Clmul.Runtime.PoolAt.workers p3.pool).1 hj).trans (WordAt.byte (ProverX64V3Clmul.Runtime.PoolAt.workers p0.pool).1 hj).symm
      · exact N.arr hT x hx
    · rw [(hI.tls i hi).2.2.2.2.1] at hx
      have hw : ThreadWord c.X.tbs i x := .inl hx
      have hX := H0.wordX i hi x hw
      obtain ⟨hne, hnp⟩ := H0.idOff x ⟨i, h0, hi, hx⟩
      have harr1 : 2 ≤ c.dc.X.T → ∀ y, InRange c.X.wp (workerBytes * c.X.T) y → st.data.dmem.get? y = m0.dmem.get? y := fun hT y hy ↦ (A.ls.keep y (H0.shX y (.inl (.inl ⟨hT, hT, .inr (.inl hy)⟩)))).1
      refine N.same x hX hne (fun h ↦ hnp ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr1 x).mp h)) fun j hj hin ↦ ?_
      by_cases hpos : 0 < (lines' j).2
      · exact (hI.tls i hi).2.2.2.2.2.2 x (.inr hw) _ ((hI.tls j hj).2.1 hpos) hin
      · unfold InRange lineBlock at hin
        simp only [show (lines' j).2 = 0 by omega, Nat.mul_zero] at hin
        omega
  have hLA := N.hp.ls.rt.2.1
  have hlv : ∀ b ∈ mBlocks pl 0 c.X.T, b ∈ σ'.live := fun b hb ↦ N.hp.live b (List.mem_append_left _ hb)
  refine ⟨σ', lines', pl, tv,
    { pc := N.pc, r12 := N.r12, rbp := N.rbp, r13 := N.r13, site := ?_, keep := fun b hb _ ↦ N.live b hb, born := hborn
      live := fun b hb ↦ ⟨hlv b hb, hborn b (hlv b hb) (N.newB b hb), fun i hi hl ↦ ?_⟩, apart := ?_, slots := N.slots, total := fun i _ t _ ↦ congrFun (congrFun N.total i) t }⟩
  · rw [show (skipE c.dc p W R c.wit g).slots = p from rfl, hMT] at E
    exact E
  · obtain ⟨rfl, hpos⟩ := mem_lineTok.mp hl
    exact N.newB _ hb ((hI.tls i hi).2.1 hpos)
  · exact (List.nodup_append.mp N.nodup).1.imp_of_mem fun {a b} ha hb hne ↦ live_apart hLA (hlv a ha) (hlv b hb) hne

/-- **The dispatch of `skip_sums`**, `2557` to `2689`: a stop at a refused allocation of the closure, or the workers' slots. -/
theorem skip_site (hp : Placed ProverProveLayer.code k) (he : LEntry c) (J : JobFile c) (hK : SiteFit skipK) (L : SkipJobLib c kJ kL S S') (H0 : SkipStart c.dc X M (WitAt c.wit V) (WitFp c.wit V) W R c.wit g lg σ0 lines m0)
    (A : AtStart k c.dc X M (WitAt c.wit V) (WitFp c.wit V) W R c.wit g σ0 lines m0 p σc st) (H : SkipAt k c M V W R g p lines bl sp' pf' pv σc st) :
    Eventually (step1 Host.exe) (fun s ↦ SkipStop kJ s ∨ ∃ σ' lines' pl tv, SkipEnd k c M p σc lines st.data σ' lines' pl tv s) st := by
  refine (head_ends skipH hp A.head).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨h1, -⟩ | h1
  · exact skip_inl hp L H0 A H h1
  · exact skip_pool hp he J hK L H h1.T2 h1

/-- **The run at `2689`** holds the slots' blocks; the frame but the site's words, and what the run reads, are as at the head. -/
theorem SkipEnd.cut {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} (he : LEntry c) (J : JobFile c) (hK : SiteFit skipK) (H : SkipAt k c M V W R g p lines bl sp' pf' pv σc st)
    (E : SkipEnd k c M p σc lines st.data σ' lines' pl tv st1) :
    LRun c lines' (mBlocks pl 0 c.X.T ++ bl) sp' pf' pv σ' st1.data ∧
      LSt c.dc 16 (KeepBut c σc st.data.dmem (LineB c lines) fun q ↦ c.X.W lines st.data.dmem q ∨ InRange p (128 * c.X.T) q) (siteDr skipK) st.data σ' st1.data := by
  have hLA := E.site.rt.2.1
  have hRB : ∀ {x}, RtMem σc c.X.T lines st.data.dmem x → Born σc st.data.dmem x ∨ LineB c lines x := fun hx ↦ hx.elim (fun h ↦ .inl (.inl h)) fun hx ↦ hx.elim (fun h ↦ .inl (.inr h)) .inr
  refine H.run.site hK he J.free H.head.rsp H.head.df E.rbp E.site (fun x hx ↦ ⟨_, H.slotsIn, hx⟩) E.keep (fun b hb ↦ or_iff_not_imp_left.mpr fun hn x hx ↦ hRB (E.born b hb hn x hx)) (fun b hb ↦ ?_) E.apart
  obtain ⟨l1, l2, l3⟩ := E.live b hb
  refine ⟨l1, (hLA.2.2 b l1).2.2.2.2.1, fun x hx ↦ ⟨hRB (l2 x hx), fun ⟨i, hi, hl⟩ ↦ ?_⟩⟩
  have hpos : 0 < (lines' i).2 := by
    by_contra h0
    have h0 : (lines' i).2 = 0 := by omega
    unfold lineBlock InRange at hl
    simp [h0] at hl
  have ha := (E.site.tls i hi).2.1 hpos
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (live_apart hLA ha l1 fun e ↦ l3 i hi (mem_lineTok.mpr ⟨e.symm, hpos⟩)) (hLA.2.2 _ ha).2.1 (hLA.2.2 b l1).2.1 hx hl

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.skip_site
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipEnd.cut
