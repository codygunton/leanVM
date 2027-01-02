module

public import ProverAsm.Bus.X64.Balance.Share.Pairs
public import ProverAsm.Bus.X64.Balance.Share.Fold
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Model.Bus.Balance.ShareEquiv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A round of the bytecode's share (directives 5576 to 5576 or 5907)

- `folds_step`: the two scalars are sent, the challenge is drawn, the two tables are folded (5835 to 5879).
- `frees_step`: the old tables are freed (5879 to 5896).
- `round_step`: a round, from its head to the next one's (`AtRound`), or to the end of the loop (`AtFolded`), or to a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Share (tmpl atF0 atF1 atG0 atG1 atN wF0 wF1 wG0 wG1 wN)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The two tables are folded** (directive 5879): the new ones' buffers are `p` and `q`, their headers at `736` and `976`. -/
structure AtNew [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (r : Nat) (wb sb p q : BitVec 64) (ws ss : Array E) (n : Nat) (y : E) (m : MachineData) : Prop where
  ctx : Ctx c F z Fs Cs pv s sp bytes σ' lines [(wb, 24 * ws.size), (sb, 24 * ss.size), (p, 24 * n), (q, 24 * n)] m
  r15 : reg m .r15 = wb
  rbx : reg m .rbx = sb
  capW : FW c m 208 ws.size
  capS : FW c m 16 ss.size
  round : FW c m 64 r
  hdrW : FW c m 736 n ∧ FW c m 744 p.toNat ∧ FW c m 752 n
  hdrS : FW c m 976 n ∧ FW c m 984 q.toNat ∧ FW c m 992 n
  weights : EsAt m.dmem p (foldHalves y ws).toList
  slots : EsAt m.dmem q (foldHalves y ss).toList

/-- **The old tables are freed** (directive 5896). -/
structure AtNext [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (r : Nat) (p q : BitVec 64) (ws ss : Array E) (n : Nat) (m : MachineData) : Prop where
  ctx : Ctx c F z Fs Cs pv s sp bytes σ' lines [(p, 24 * n), (q, 24 * n)] m
  r13 : reg m .r13 = p
  r12 : reg m .r12 = BitVec.ofNat 64 n
  r14 : reg m .r14 = BitVec.ofNat 64 n
  rbp : reg m .rbp = BitVec.ofNat 64 n
  round : FW c m 64 r
  ptrS : FW c m 56 q.toNat
  capW : FW c m 32 n
  weights : EsAt m.dmem p ws.toList
  slots : EsAt m.dmem q ss.toList

end

public section

/-- A round's message is the two coefficients that are not the middle one. -/
theorem wire_terms (ws ss : Array E) (h : ws.size = ss.size) : wire none (prodRound (ws, ss)) = [sumTo (ws.size / 2) (term0 ws ss), sumTo (ws.size / 2) (term2 ws ss)] := by
  rw [wire_prodRound ws ss h]
  simp only [shareCoeffs, ← h, Nat.min_self]
  rfl

/-- **One more round of the specification.** -/
theorem shareAt_succ (a : BalanceArgs) {r : Nat} {s : BusState} {ws ss : Array E} {sp sp' : Sponge} {bytes : List UInt8} (h : transcriptRun (shareAt a r) sp = some ((s, ws, ss), sp', bytes)) (hs : ws.size = ss.size) :
    let x := sumTo (ws.size / 2) (term0 ws ss); let y := sumTo (ws.size / 2) (term2 ws ss); let sp2 := Transcript.observed (Transcript.observed sp' x) y
    transcriptRun (shareAt a (r + 1)) sp = some ((s, foldHalves (Transcript.sampled sp2).1 ws, foldHalves (Transcript.sampled sp2).1 ss), (Transcript.sampled sp2).2, bytes ++ x.toBytes ++ y.toBytes) := by
  have e : shareAt a (r + 1) = (shareAt a r).bind fun x ↦ (Script.sendList (wire none (prodRound x.2))).bind fun _ ↦ Script.sample fun y ↦ .ret (x.1, prodFold x.2 y) := by
    unfold shareAt
    simp only [ProverAsm.Model.Bus.Balance.script_bind_assoc, ProverAsm.Model.Bus.Balance.script_ret_bind]
    refine bind_congr fun s ↦ bind_congr fun _ ↦ ?_
    rw [List.replicate_succ', sumcheck_split]
    simp only [ProverAsm.Model.Bus.Balance.script_bind_assoc, ProverAsm.Model.Bus.Balance.script_ret_bind, sumcheckBy, sampleE_bind]
    rfl
  intro x y sp2
  rw [e, transcriptRun_bind, h, Option.bind_some, wire_terms ws ss hs]
  simp only [Script.sendList, LeanVM.Prover.Script.bind, transcriptRun, Option.map_some, prodFold, foldHalves_eq, List.append_nil, List.append_assoc]
  rfl

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8}
  {r n : Nat} {wb sb p q : BitVec 64} {ws ss : Array E} {y : E} {S0 Sw : Nat} {offS : Nat}

/-- **The two scalars are sent, the challenge is drawn and the two tables are folded** (directives 5835 to 5879). -/
theorem folds_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtSums c F z Fs Cs pv s sp bytes σ' lines r wb sb ws ss n st.data) (hn : ws.size = 2 * n ∧ ss.size = 2 * n) (hn0 : 0 < n)
    (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 60) (hpc : st.pc = Host.addrOf (k + 5835)) (hr : Reaches s0 st) :
    let x := sumTo n (term0 ws ss); let w := sumTo n (term2 ws ss); let sp2 := Transcript.observed (Transcript.observed sp x) w
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5879) ∧ ∃ pv' σ'' p q, AtNew c F z Fs Cs pv' s (Transcript.sampled sp2).2 (bytes ++ x.toBytes ++ w.toBytes) σ'' lines r wb sb p q ws ss n (Transcript.sampled sp2).1 st'.data) ∨
      BalanceRefused k s0 st') st := by
  intro x w sp2
  have hS1 : S0 + 73728 ≤ c.S := hS
  have ht := h.tabs
  have cs : ∀ r : Reg64, r = .r15 ∨ r = .rbx → calleeSaved r = true ∧ r ≠ .rsp := fun r hr ↦ by rcases hr with rfl | rfl <;> exact ⟨rfl, by decide⟩
  -- The first scalar.
  refine (eventually_reaches (ht.ctx.body.scalar hB hp hS hE ht.ctx.sent (by omega) (i := 5835) (o := 272) (j := 5838) (by decide +kernel) (by decide) h.c0 hpc hr)).bind fun st1 ⟨h1, hr1⟩ ↦ ?_
  rcases h1 with ⟨hpc1, pv1, σ1, b1, t1, stay1, reg1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  have hl1 : (c.a.ps.proof ++ (bytes ++ x.toBytes)).length < 2 ^ 61 := by
    rw [List.length_append] at hl
    rw [List.length_append, List.length_append, NativeProver.Transcript.length_toBytes]
    have : ProverAsm.Statement.Transcript.scalarSize = 24 := rfl
    omega
  refine (eventually_reaches (b1.scalar hB hp hS hE t1 hl1 (i := 5838) (o := 320) (j := 5841) (by decide +kernel) (by decide) ((stay1.eqs (o := 320) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) h.c2) hpc1
    (hr.trans hr1))).bind fun st2 ⟨h2, hr2⟩ ↦ ?_
  rcases h2 with ⟨hpc2, pv2, σ2, b2, t2, stay2, reg2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  -- The challenge.
  refine (eventually_reaches (b2.draw hB hp hS hE t2 (jt := [(5845, 5852)]) (i := 5841) (j := 5856) (by decide +kernel) hpc2)).bind fun st3 ⟨⟨hpc3, b3, t3, hy, stay3, reg3⟩, hr3⟩ ↦ ?_
  have stay := (stay1.trans stay2).trans stay3
  have ctx3 := ht.ctx.keep hE b3 t3 (stay.sub fun b hb ↦ List.mem_append_left _ hb) (by decide)
  have hX : ∀ b ∈ [(wb, 24 * ws.size), (sb, 24 * ss.size)], b ∈ rest0 c F z Fs Cs s ++ [(wb, 24 * ws.size), (sb, 24 * ss.size)] := fun b hb ↦ List.mem_append_right _ hb
  have hwX : (wb, 24 * ws.size) ∈ [(wb, 24 * ws.size), (sb, 24 * ss.size)] := List.mem_cons_self
  have hsX : (sb, 24 * ss.size) ∈ [(wb, 24 * ws.size), (sb, 24 * ss.size)] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have es : ∀ {X : List (BitVec 64 × Nat)} {d d' : DataMem} {b : BitVec 64} {t : Array E}, OwnSame X d d' → (b, 24 * t.size) ∈ X → EsAt d b t.toList → EsAt d' b t.toList := fun ho hb h ↦ (Eqs.ofOwn ho (by rw [Array.length_toList]; exact .inr ⟨_, hb, rfl, le_rfl⟩)).es h
  have e15 : reg st3.data .r15 = wb := (reg3 _ rfl (by decide)).trans ((reg2 _ rfl (by decide)).trans ((reg1 _ rfl (by decide)).trans ht.r15))
  have ebx : reg st3.data .rbx = sb := (reg3 _ rfl (by decide)).trans ((reg2 _ rfl (by decide)).trans ((reg1 _ rfl (by decide)).trans ht.rbx))
  -- The weights.
  refine (eventually_reaches (fold_call (i := 5856) (o := 32) (ret := 5868) (res := 736) (v := 21) (S1 := wF0.S0) hB hp hS hE ctx3 (hr.trans (hr1.trans (hr2.trans hr3))) hpc3 e15 ebx wF0 (by decide +kernel) (.inl rfl) (.inl ⟨rfl, rfl⟩) hn.1 hn0 hwX
    (es (stay.own.sub hX) hwX ht.weights) (stay.fw ht.halfW (by decide) (by decide)) hy)).bind fun st4 ⟨h4, hr4⟩ ↦ ?_
  rcases h4 with ⟨hpc4, p, σ4, ctx4, a0, a1, a2, a3, stay4, reg4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  have stay34 := (stay.sub hX).trans stay4
  -- The slots.
  refine (fold_call (i := 5868) (o := 56) (ret := 5879) (res := 976) (v := 22) (S1 := wF1.S0) hB hp hS hE ctx4 (hr.trans (hr1.trans (hr2.trans (hr3.trans hr4)))) hpc4 ((reg4 _ rfl (by decide)).trans e15) ((reg4 _ rfl (by decide)).trans ebx) wF1 (by decide +kernel)
    (.inr rfl) (.inr ⟨rfl, rfl⟩) hn.2 hn0 (List.mem_append_left _ hsX) (es stay34.own hsX ht.slots) (stay34.fw ht.halfS (by decide) (by decide)) ((stay4.eqs (o := 896) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hy)).mono
    fun st5 h5 ↦ ?_
  rcases h5 with ⟨hpc5, q, σ5, ctx5, d0, d1, d2, d3, stay5, reg5⟩ | h5
  swap
  · exact .inr h5
  have all := stay34.trans (stay5.sub fun b hb ↦ List.mem_append_left _ hb)
  have hnp : (foldHalves (Transcript.sampled sp2).1 ws).size = n := by rw [size_foldHalves, hn.1]; omega
  refine .inl ⟨hpc5, pv2, σ5, p, q, ctx5, (reg5 _ rfl (by decide)).trans ((reg4 _ rfl (by decide)).trans e15), (reg5 _ rfl (by decide)).trans ((reg4 _ rfl (by decide)).trans ebx), all.fw ht.capW (by decide) (by decide), all.fw ht.capS (by decide) (by decide),
    all.fw ht.round (by decide) (by decide), ⟨stay5.fw a0 (by decide) (by decide), stay5.fw a1 (by decide) (by decide), stay5.fw a2 (by decide) (by decide)⟩, ⟨d0, d1, d2⟩, es stay5.own (by rw [hnp]; exact List.mem_append_right _ (List.mem_singleton_self _)) a3, d3⟩

/-! ## The frees -/

/-- **A block that is held beside is freed**, from the leaf `st1` of a walk that calls `free`. -/
theorem Ctx.free {X : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {m : MachineData} {st1 : MachineState} {L : List (Nat × Nat)} {i : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c)
    (h : Ctx c F z Fs Cs pv s sp bytes σ' lines (b :: X) m) (h1 : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ b :: X)) 8 st1.data) (h2 : Sent c pv sp bytes σ' st1.data)
    (h3 : Stay c L (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) m st1.data) (hc : ctxClear L = true) (hpc : st1.pc = Kraken.label! "free") (hret : retOf st1.data = Host.addrOf (k + i)) (hdi : reg st1.data .rdi = b.1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i) ∧ ∃ σ'', Ctx c F z Fs Cs pv s sp bytes σ'' lines X st'.data ∧ Stay c L X m st'.data ∧ Stay c [] X st1.data st'.data ∧ ∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) st1 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩ := hB.contracts.1
  have hn := own_nodup h1.call
  have hmid : (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ b :: X)).Perm (b :: (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X))) := by
    simp only [← List.append_assoc]
    exact List.perm_middle
  have hnb := (List.nodup_cons.mp (hmid.nodup_iff.mp hn)).1
  have hf : (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ b :: X)).filter (· ≠ b) = psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := by
    simp only [List.mem_append, not_or] at hnb
    obtain ⟨n1, n2, n3⟩ := hnb
    have keep : ∀ l : List (BitVec 64 × Nat), b ∉ l → l.filter (· ≠ b) = l := fun l hl ↦ List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun e ↦ hl (e ▸ hx)
    rw [List.filter_append, List.filter_append, List.filter_cons_of_neg (by simp), keep _ n1, keep _ n2, keep _ n3]
  refine free_step_all (F := 2456) hE.home hE.args hfree (Sr := S0) (by omega) (by decide) (by decide) h1.call (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) hpc hdi fun st' σ'' e1 e2 e3 e4 e5 e6 _ e8 ↦ .done _ ?_
  rw [hf] at e2 e5
  have hb' : Body c σ'' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) 0 st'.data := ⟨e2, holeKept_trans h1.hole e8⟩
  have hs' : Sent c pv sp bytes σ'' st'.data := h2.keep (fun b hb _ ↦ e2.own.live b (List.mem_append_left _ hb)) e6 (e5.sub fun b hb ↦ List.mem_append_left _ hb)
  have st2 : Stay c L (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) m st'.data := ⟨(h3.fr.trans e4).mono (by
    rw [List.append_nil]
    exact List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))), h3.own.trans e5⟩
  exact ⟨e1.trans hret, σ'', h.keep hE hb' hs' (st2.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hc, st2.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb), ⟨e4, e5.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)⟩, e3⟩

/-- `free`'s GOT slot as the one region of a template. -/
theorem got_region {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {l : Label} (hE : AtEntry c) (h : Body c σ' lines own δ m) (hl : l ∈ runtimeSyms) :
    AllOf (Seen c.S c.m0 64 m.dmem) [(gotAddr l, 8)] ∧ WordAt m.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat := by
  refine ⟨⟨got_seen hE.home hE.argGot h.call hl, trivial⟩, ?_⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact ((got_at h.call).1 _ hl).1

/-- **The old tables are freed** (directives 5879 to 5896): no capacity is `0`. -/
theorem frees_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtNew c F z Fs Cs pv s sp bytes σ' lines r wb sb p q ws ss n y st.data) (hn : ws.size = 2 * n ∧ ss.size = 2 * n)
    (hn0 : 0 < n) (hn8 : n < 2 ^ 62) (hpc : st.pc = Host.addrOf (k + 5879)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5896) ∧ ∃ σ'', AtNext c F z Fs Cs pv s sp bytes σ'' lines r p q (foldHalves y ws) (foldHalves y ss) n st'.data) st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have on : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := BackWalks.ofNat_lt
  have es : ∀ {X : List (BitVec 64 × Nat)} {d d' : DataMem} {b : BitVec 64} {t : Array E}, OwnSame X d d' → (b, 24 * t.size) ∈ X → EsAt d b t.toList → EsAt d' b t.toList := fun ho hb h ↦ (Eqs.ofOwn ho (by rw [Array.length_toList]; exact .inr ⟨_, hb, rfl, le_rfl⟩)).es h
  have np : (foldHalves y ws).size = n := by rw [size_foldHalves, hn.1]; omega
  have nq : (foldHalves y ss).size = n := by rw [size_foldHalves, hn.2]; omega
  -- The weights.
  let vs : List (BitVec 64) := [gotAddr "free", 0, 0, wb, sb, BitVec.ofNat 64 ws.size, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 n, p, BitVec.ofNat 64 n, BitVec.ofNat 64 n, q, BitVec.ofNat 64 n]
  have hrs : atG0.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(gotAddr "free", 8)] := rfl
  obtain ⟨hg, hgw⟩ := got_region hE h.ctx.body BackWalks.free_sym
  refine h.ctx.body.go (vs := vs) hE hS2 hp wG0 hrs hg (List.pairwise_singleton _ _) hpc ⟨h.ctx.body.call.rsp.trans (body_rsp 2456), h.r15, h.rbx, trivial⟩
    ⟨⟨rfl, hgw⟩, ⟨rfl, fwin h.hdrW.1 (on (by omega))⟩, ⟨rfl, fwin h.hdrW.2.1 rfl⟩, ⟨rfl, fwin h.hdrW.2.2 (on (by omega))⟩, ⟨rfl, fwin h.hdrS.1 (on (by omega))⟩, ⟨rfl, fwin h.hdrS.2.1 rfl⟩, ⟨rfl, fwin h.hdrS.2.2 (on (by omega))⟩,
      ⟨rfl, fwin h.capW (on (by omega))⟩, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl _ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (BackWalks.eq_zero hl.2.1.1).symm
    have h0 : (BitVec.ofNat 64 ws.size).toNat = 0 := h0
    rw [on (by omega)] at h0
    omega
  obtain ⟨g1, g2, g3⟩ := h.ctx.leaf (wb := []) (bs := [(sb, 24 * ss.size), (p, 24 * n), (q, 24 * n)]) (o := 0) (δ' := 8) (lim := [(0, 0, 8), (0, 40, 48), (0, 64, 72)]) hE hS2 hrs hg (List.pairwise_singleton _ _) hl (by decide +kernel) rfl (by decide +kernel)
    (fun p hp ↦ .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)) (fun b hb ↦ by cases hb) fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, List.not_mem_nil⟩
  refine (h.ctx.free hB hS hE g1 g2 g3 (by decide) hl.2.2.1 hl.2.2.2 (tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel))).bind fun st2 ⟨hpc2, σ2, ctx2, stay2, stay12, reg2⟩ ↦ ?_
  have f32 : FW c st1.data 32 n := fwout hrs hl (x := .var 30) (by decide +kernel) (on (by omega))
  have f56 : FW c st1.data 56 q.toNat := fwout hrs hl (x := .var 34) (by decide +kernel) rfl
  have rg : ∀ {r : Reg64} {x : Sym}, calleeSaved r = true → wG0.S1.reg r = some x → reg st2.data r = x.eval (atG0.envAt k (ghosts c.m0 2456 vs) st.data) := fun h1 h2 ↦ (reg2 _ h1).trans (tmpl_reg (st := st) hl h2)
  -- The slots.
  let vs2 : List (BitVec 64) := [gotAddr "free", 0, 0, 0, sb, BitVec.ofNat 64 ss.size, 0, 0, 0, 0, 0, 0, 0, p, BitVec.ofNat 64 n, BitVec.ofNat 64 n, 0, BitVec.ofNat 64 n]
  have hrs2 : atG1.regions (ghosts c.m0 2456 vs2) = frameReg c.m0 2456 64 :: [(gotAddr "free", 8)] := rfl
  obtain ⟨hg2, hgw2⟩ := got_region hE ctx2.body BackWalks.free_sym
  have hpX : (p, 24 * (foldHalves y ws).size) ∈ [(sb, 24 * ss.size), (p, 24 * n), (q, 24 * n)] := by rw [np]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hqX : (q, 24 * (foldHalves y ss).size) ∈ [(sb, 24 * ss.size), (p, 24 * n), (q, 24 * n)] := by rw [nq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have w2 : EsAt st2.data.dmem p (foldHalves y ws).toList := es stay2.own hpX h.weights
  have s2 : EsAt st2.data.dmem q (foldHalves y ss).toList := es stay2.own hqX h.slots
  have f2 : FW c st2.data 32 n ∧ FW c st2.data 56 q.toNat := ⟨stay12.fw f32 (by decide) (by decide), stay12.fw f56 (by decide) (by decide)⟩
  refine ctx2.body.go (vs := vs2) hE hS2 hp wG1 hrs2 hg2 (List.pairwise_singleton _ _) hpc2 ⟨ctx2.body.call.rsp.trans (body_rsp 2456), rg (r := .rbx) (x := .var 22) rfl (by decide +kernel), rg (r := .r13) (x := .var 31) rfl (by decide +kernel),
      rg (r := .r12) (x := .var 32) rfl (by decide +kernel), rg (r := .r14) (x := .var 33) rfl (by decide +kernel), rg (r := .rbp) (x := .var 35) rfl (by decide +kernel), trivial⟩
    ⟨⟨rfl, hgw2⟩, ⟨rfl, fwin (stay2.fw h.capS (by decide) (by decide)) (on (by omega))⟩, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ ⟨fun st3 hl2 _ ↦ ?_, fun st3 hl2 _ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (BackWalks.eq_zero hl2.2.1.1).symm
    have h0 : (BitVec.ofNat 64 ss.size).toNat = 0 := h0
    rw [on (by omega)] at h0
    omega
  obtain ⟨g1, g2, g3⟩ := ctx2.leaf (wb := []) (bs := [(p, 24 * n), (q, 24 * n)]) (o := 0) (δ' := 8) (lim := [(0, 0, 8)]) hE hS2 hrs2 hg2 (List.pairwise_singleton _ _) hl2 (by decide +kernel) rfl (by decide +kernel)
    (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, List.not_mem_nil⟩
  refine (ctx2.free hB hS hE g1 g2 g3 (by decide) hl2.2.2.1 hl2.2.2.2 (tmpl_reg (st := st2) hl2 (v := .var 22) (by decide +kernel))).mono fun st4 ⟨hpc4, σ4, ctx4, stay4, _, reg4⟩ ↦ ?_
  have rg2 : ∀ {r : Reg64} {x : Sym}, calleeSaved r = true → wG1.S1.reg r = some x → reg st4.data r = x.eval (atG1.envAt k (ghosts c.m0 2456 vs2) st2.data) := fun h1 h2 ↦ (reg4 _ h1).trans (tmpl_reg (st := st2) hl2 h2)
  exact ⟨hpc4, σ4, ctx4, rg2 (r := .r13) (x := .var 31) rfl (by decide +kernel), rg2 (r := .r12) (x := .var 32) rfl (by decide +kernel), rg2 (r := .r14) (x := .var 33) rfl (by decide +kernel), rg2 (r := .rbp) (x := .var 35) rfl (by decide +kernel),
    stay4.fw (stay2.fw h.round (by decide) (by decide)) (by decide) (by decide), stay4.fw f2.2 (by decide) (by decide), stay4.fw f2.1 (by decide) (by decide),
    es stay4.own (by rw [np]; exact List.mem_cons_self) w2, es stay4.own (by rw [nq]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) s2⟩

/-- **The edge of the loop** (directives 5896 to 5576 or 5907). -/
theorem next_step (hp : Placed balanceCode k) (hS : 2464 ≤ c.S) (hE : AtEntry c) (h : AtNext c F z Fs Cs pv s sp bytes σ' lines r p q ws ss n st.data) (hr : r < 4) (hn : n = 2 ^ (3 - r)) (hsz : ws.size = n ∧ ss.size = n)
    (hw : transcriptRun (shareAt c.a (r + 1)) c.a.ps.sponge = some ((s, ws, ss), sp, bytes)) (hpc : st.pc = Host.addrOf (k + 5896)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5576) ∧ AtRound c (r + 1) F z Fs Cs p q pv s ws ss sp bytes σ' lines st'.data) ∨
      (st'.pc = Host.addrOf (k + 5907) ∧ AtFolded c F z Fs Cs p q pv s ws ss sp bytes σ' lines st'.data)) st := by
  have hle : n ≤ 8 := hn ▸ Nat.pow_le_pow_right (by decide) (show 3 - r ≤ 3 by omega)
  have on : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := BackWalks.ofNat_lt
  let vs : List (BitVec 64) := [0, 0, 0, 0, 0, BitVec.ofNat 64 r, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 n, p, BitVec.ofNat 64 n, BitVec.ofNat 64 n, q, BitVec.ofNat 64 n]
  have hrs : atN.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  have hinc : BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (r + 1) := by rw [add64, ← BitVec.ofNat_add]
  have hX : ∀ b ∈ [(p, 24 * n), (q, 24 * n)], b ∈ [(p, 24 * n), (q, 24 * n)] ∧ b ∉ ([] : List (BitVec 64 × Nat)) := fun b hb ↦ ⟨hb, List.not_mem_nil⟩
  have body : ∀ {st' : MachineState} {lf : Leaf}, lf.Holds (atN.envAt k (ghosts c.m0 2456 vs) st.data) k st' → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → writesWithin lf.S [(0, 72, 80), (0, 216, 224), (0, 24, 32)] = true →
      ShareBody c (r + 1) F z Fs Cs p q pv s ws ss sp bytes σ' lines st'.data ∧ Stay c [(64, 72), (208, 216), (16, 24)] [(p, 24 * n), (q, 24 * n)] st.data st'.data := fun hl h1 h2 ↦ by
    obtain ⟨g1, g2⟩ := h.ctx.walk (wb := []) hE hS hrs trivial .nil hl h1 h2 (fun p hp ↦ .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)) (fun b hb ↦ by cases hb) hX (by decide)
    have e1 := (Eqs.ofOwn (p := p) (n := 24 * ws.toList.length) g2.own (by rw [Array.length_toList, hsz.1]; exact .inr ⟨_, List.mem_cons_self, rfl, le_rfl⟩)).es h.weights
    have e2 := (Eqs.ofOwn (p := q) (n := 24 * ss.toList.length) g2.own (by rw [Array.length_toList, hsz.2]; exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, le_rfl⟩)).es h.slots
    have hz : 2 ^ (4 - (r + 1)) = n := (congrArg (2 ^ ·) (show 4 - (r + 1) = 3 - r by omega)).trans hn.symm
    refine ⟨⟨?_, g1.sent, hw, ⟨hsz.1.trans hz.symm, hsz.2.trans hz.symm⟩, g1.words0, g1.wPtr, g1.cwPtr, g1.point, g1.claims, g1.forms, e1, e2⟩, g2⟩
    rw [hsz.1, hsz.2]
    simpa only [rest0, List.append_assoc] using g1.body
  have test : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 23) (.lit 1)) (.lit 4))).eval (atN.envAt k (ghosts c.m0 2456 vs) st.data) = b → (b = true ↔ r + 1 < 4) := fun {b} hb ↦ by
    have hb : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)) = b := hb
    rw [hinc] at hb
    rw [← hb]
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  refine h.ctx.body.go (vs := vs) hE hS hp wN hrs trivial .nil hpc ⟨h.ctx.body.call.rsp.trans (body_rsp 2456), h.r13, h.r12, h.r14, h.rbp, trivial⟩ ⟨⟨rfl, fwin h.round (on (by omega))⟩, ⟨rfl, fwin h.ptrS rfl⟩, ⟨rfl, fwin h.capW (on (by omega))⟩, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · obtain ⟨g1, g2⟩ := body hl (by decide +kernel) (by decide +kernel)
    refine .done _ (.inl ⟨hl.2.2, g1, (test hl.2.1.1).mp rfl, tmpl_reg (st := st) hl (v := .var 31) (by decide +kernel), ?_, tmpl_reg (st := st) hl (v := .var 34) (by decide +kernel), ?_, ?_, ?_, ?_⟩)
    · rw [tmpl_reg (st := st) hl (v := .var 32) (by decide +kernel), hsz.1]; exact on (by omega)
    · rw [tmpl_reg (st := st) hl (v := .var 35) (by decide +kernel), hsz.2]; exact on (by omega)
    · rw [hsz.1]; exact fwout hrs hl (x := .var 30) (by decide +kernel) (on (by omega))
    · rw [hsz.2]; exact fwout hrs hl (x := .var 33) (by decide +kernel) (on (by omega))
    · exact fwout hrs hl (x := .bin .add .W64 (.var 23) (.lit 1)) (by decide +kernel) ((congrArg BitVec.toNat hinc).trans (on (by omega)))
  · obtain ⟨g1, g2⟩ := body hl (by decide +kernel) (by decide +kernel)
    have h3 : r = 3 := by
      have := (test hl.2.1.1).not.mp (by decide)
      omega
    subst h3
    refine .done _ (.inr ⟨hl.2.2, g1, tmpl_reg (st := st) hl (v := .var 31) (by decide +kernel), ?_, ?_, ?_, g2.fw h.ptrS (by decide) (by decide)⟩)
    · rw [tmpl_reg (st := st) hl (v := .var 33) (by decide +kernel), hsz.2]; exact on (by omega)
    · rw [tmpl_reg (st := st) hl (v := .var 35) (by decide +kernel), hsz.2]; exact on (by omega)
    · rw [hsz.1]; exact g2.fw h.capW (by decide) (by decide)

/-- **A round of the bytecode's share** (directives 5576 to 5576 or 5907): to the next round's head, to the end of the loop, or to a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem round_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtRound c r F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5576)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5576) ∧ ∃ wb' sb' pv' ws' ss' sp' bytes' σ'', AtRound c (r + 1) F z Fs Cs wb' sb' pv' s ws' ss' sp' bytes' σ'' lines st'.data) ∨
      (st'.pc = Host.addrOf (k + 5907) ∧ ∃ wb' sb' pv' ws' ss' sp' bytes' σ'', AtFolded c F z Fs Cs wb' sb' pv' s ws' ss' sp' bytes' σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have hr4 := h.range
  have h2 : 2 ^ (4 - r) = 2 * 2 ^ (3 - r) := by rw [show 4 - r = (3 - r) + 1 by omega, Nat.pow_succ]; omega
  have hn : ws.size = 2 * 2 ^ (3 - r) ∧ ss.size = 2 * 2 ^ (3 - r) := ⟨h.share.size.1.trans h2, h.share.size.2.trans h2⟩
  have hpos : 0 < 2 ^ (3 - r) := Nat.two_pow_pos _
  have hle : 2 ^ (3 - r) ≤ 8 := Nat.pow_le_pow_right (by decide) (show 3 - r ≤ 3 by omega)
  have hl := hE.short_share (r := r) (by omega) h.share.walked
  have hw := shareAt_succ c.a h.share.walked (hn.1.trans hn.2.symm)
  rw [show ws.size / 2 = 2 ^ (3 - r) by omega] at hw
  refine (eventually_reaches (sums_step hE hS2 hp h hpc)).bind fun st1 ⟨⟨hpc1, h1⟩, hr1⟩ ↦ ?_
  refine (folds_step hB hp hS hE h1 hn hpos hl hpc1 (hr.trans hr1)).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, pv2, σ2, p, q, h2⟩ | h2
  swap
  · exact .done _ (.inr (.inr h2))
  refine (frees_step hB hp hS hE h2 hn hpos (by omega) hpc2).bind fun st3 ⟨hpc3, σ3, h3⟩ ↦ ?_
  refine (next_step hp hS2 hE h3 hr4 rfl ⟨by rw [size_foldHalves, hn.1]; omega, by rw [size_foldHalves, hn.2]; omega⟩ hw hpc3).mono fun st4 h4 ↦ ?_
  exact h4.imp (fun ⟨e, h⟩ ↦ ⟨e, _, _, _, _, _, _, _, _, h⟩) fun ⟨e, h⟩ ↦ .inl ⟨e, _, _, _, _, _, _, _, _, h⟩

/-- **The share's loop** (directives 5576 to 5907), from any round. -/
theorem rounds_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtRound c r F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5576)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5907) ∧ ∃ wb' sb' pv' ws' ss' sp' bytes' σ'', AtFolded c F z Fs Cs wb' sb' pv' s ws' ss' sp' bytes' σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  obtain ⟨t, ht⟩ : ∃ t, t + r = 4 := ⟨4 - r, by have := h.range; omega⟩
  induction t generalizing r wb sb pv ws ss sp bytes σ' st with
  | zero => exact absurd h.range (by omega)
  | succ t ih =>
    refine (eventually_reaches (round_step hB hp hS hE h hpc hr)).bind fun st' ⟨h', hr'⟩ ↦ ?_
    rcases h' with ⟨e, wb', sb', pv', ws', ss', sp', bytes', σ'', h'⟩ | h'
    · exact ih h' e (hr.trans hr') (by omega)
    · exact .done _ h'

#guard_axioms folds_step
#guard_axioms round_step
#guard_axioms rounds_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
