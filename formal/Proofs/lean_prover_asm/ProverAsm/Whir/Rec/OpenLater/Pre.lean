module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Rec.Kit.Entry
public import ProverX64V3Clmul.Whir.Open.Contract
import ProverAsm.Heavy

/-!
# The openings of a later level: what `LigeroWitness::open` asks

`open_pre`: at its call from the recursive prover's body (directives 3318 and 7720), with the commitment at `1680(%rsp)`, the result at `3136(%rsp)` and the queries in a held block, the precondition
`OpenPre` holds.
-/

namespace ProverAsm.Whir.Rec.OpenLater

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir.X64 (recTables calleeTables)
open ProverAsm.Model.Whir.Recursive (wordAt ligeroCommitExt ligeroCodes ligeroRow)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (OpenArgs OpenPre openTables openRo WitnessAt rowWords lanes witnessBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The call's arguments**: the commitment of the polynomial `poly` at word 1680 of the frame, the queries `qs` at `q`. -/
def openArgs (m0 : MachineData) (b : DataBufs) (poly : Array E) (cols : Nat) (level : Whir.Level) (q : BitVec 64) (qs : List Nat) : OpenArgs where
  w := fr m0 1680
  b := b
  N := cols + level.logInvRate
  start := level.logInvRate
  lane := fun c ↦ (List.range (2 ^ cols)).toArray.map fun x ↦ wordAt poly (x * (3 * 2 ^ level.fold) + c)
  word := ligeroCommitExt poly cols level.fold level.logInvRate
  q := q
  qs := qs

end

public section

/-- The read-only data of `open` is among the recursive prover's. -/
theorem openTables_sub {t : Label × List UInt8} (ht : t ∈ openTables) : t ∈ recTables ++ calleeTables := by
  have : ∀ t ∈ openTables, t ∈ recTables ++ calleeTables := by decide +kernel
  exact this t ht

theorem openTables_pos : ∀ t ∈ openTables, 0 < t.2.length := by decide +kernel

/-- **A leaf is the codeword's row.** -/
theorem leaf_eq (poly : Array E) (cols k rate r : Nat) :
    ligeroCommitExt poly cols k rate r =
      (List.range (3 * 2 ^ k)).map fun l ↦ codewordAt (cols + rate) rate (fun c ↦ (List.range (2 ^ cols)).toArray.map fun x ↦ wordAt poly (x * (3 * 2 ^ k) + c)) r l := by
  unfold ligeroCommitExt ligeroRow
  refine List.map_congr_left fun c hc ↦ ?_
  have hc := List.mem_range.mp hc
  unfold codewordAt
  rw [Nat.add_sub_cancel]
  congr 1
  rw [ligeroCodes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hc]
  simp only [Option.getD_some]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [Nat.mul_comm, Nat.add_comm]

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
theorem eq_one {x y : BitVec 64} (h : InRange x 1 y) : y = x := by
  unfold InRange at h
  have : (y - x).toNat = 0 := by omega
  exact sub_eq_zero.mp (BitVec.eq_of_toNat_eq this)

/-- Two different held blocks are apart. -/
theorem own_apart (h : OwnOk S m0 σ' own) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  have hp := List.pairwise_iff_getElem.mp h.apart
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · exact hp i j hi hj hl
  · exact absurd rfl hne
  · exact (hp j i hj hi hl).symm

theorem Apart.sub {a b : BitVec 64} {n n' k k' : Nat} (h : Apart a n b n') (hk : k ≤ n) (hk' : k' ≤ n') : Apart a k b k' := by
  unfold Apart at h ⊢
  omega

/-- **Parts of held blocks at different addresses are apart.** -/
theorem bufs_apart (h : OwnOk S m0 σ' own) {rs : List (BitVec 64 × Nat)} (hb : ∀ r ∈ rs, BufOk own r) (hn : (rs.map (·.1)).Nodup) : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hne ↦ ?_) (List.pairwise_map.mp hn)
  obtain ⟨⟨n, h1, h2⟩, -⟩ := hb r hr
  obtain ⟨⟨n', h3, h4⟩, -⟩ := hb r' hr'
  exact Apart.sub (own_apart (b := (r.1, n)) (b' := (r'.1, n')) h h2 h4 fun he ↦ hne (Prod.mk.inj he).1) h1 h3

/-- **The precondition of `open`.** -/
theorem open_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 16) ≤ S)
    {b : DataBufs} {poly : Array E} {cols : Nat} {level : Whir.Level} {q : BitVec 64} {qs : List Nat}
    (hdi : reg m .rdi = fr m0 3136) (hsi : reg m .rsi = fr m0 1680) (hdx : reg m .rdx = q) (hcx : (reg m .rcx).toNat = qs.length)
    (hc : CommitmentHeld own (fr m0 1680) b poly cols level m) (hlanes : FrWord m0 1848 (2 ^ level.fold) m)
    (hq : UsizesAt m.dmem q qs) (hqb : BufOk own (q, 8 * qs.length)) (hn : (laterBufs m0 1680 m ++ [q]).Nodup)
    (hf : level.fold = 4) (hN : 0 < cols + level.logInvRate) (hN' : cols + level.logInvRate ≤ 54) (hql : qs.length ≤ 1000) (hqs : ∀ x ∈ qs, x < 2 ^ (cols + level.logInvRate)) :
    OpenPre rt Sr σ' T pool wp cell { sc with lines := lines' } (openArgs m0 b poly cols level q qs) m := by
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have R0 := ro_of hE hI
  have hfr0 : recFrame = 7816 := rfl
  have hwb : witnessBytes = 176 := rfl
  have hw0 : (3 * 2 ^ level.fold) = rowWords := by rw [hf]; rfl
  have hS : 48 ≤ S := by unfold recFrame at hSr; omega
  have hSf : Sr + (recFrame + 8) ≤ S := by omega
  have h8 : 8 ≤ recFrame + 8 := by omega
  have hS0 : recFrame ≤ S := by omega
  obtain ⟨cw, hcw, hbufs, hregs⟩ := hc.regs hN
  have hr1 := H.rsp
  have hrm : (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [h.rsp, H.sub (by omega)]
  have hbase : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hrm]
  have fnat : ∀ {o : Nat}, o < recFrame + 8 + 8 → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun ho ↦ H.slot_nat hA.wrap hS0 ho
  have hmem : ∀ {r : BitVec 64 × Nat}, BufOk own r → ∃ n, r.2 ≤ n ∧ (r.1, n) ∈ own := fun h ↦ h.1
  -- The regions: two of the frame, the queries, the empty message, the commitment's four buffers.
  have hrs : (openArgs m0 b poly cols level q qs).regions m = [(fr m0 3136, 48), (fr m0 1680, witnessBytes), (q, 8 * qs.length), (8#64, 0)] ++ [cw] ++
      [(b.ev, 8 * (nttEvals (cols + level.logInvRate)).length), (b.tb, tableBytes * (cols + level.logInvRate)),
        (b.nodes, 32 * (cutNodes (cols + level.logInvRate) (cutOf (cols + level.logInvRate)) (ligeroCommitExt poly cols level.fold level.logInvRate)).length)] := by
    unfold OpenArgs.regions
    rw [hdi, show (openArgs m0 b poly cols level q qs).w = fr m0 1680 from rfl, hcw]
    rfl
  have hb : ∀ r ∈ [(q, 8 * qs.length), cw, (b.ev, 8 * (nttEvals (cols + level.logInvRate)).length), (b.tb, tableBytes * (cols + level.logInvRate)),
      (b.nodes, 32 * (cutNodes (cols + level.logInvRate) (cutOf (cols + level.logInvRate)) (ligeroCommitExt poly cols level.fold level.logInvRate)).length)], BufOk own r := fun r hr ↦
    (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hqb) (hregs r)
  have hbN := bufs_apart h.own hb (by
    rw [hbufs] at hn
    have := List.nodup_append_comm.mp hn
    simpa using this)
  have hfr : ∀ {o n : Nat}, o + n ≤ recFrame - 48 → NoWrap (fr m0 o) n ∧ ∀ x, InRange (fr m0 o) n x → Mine S a.ps own m0 x ∧ ¬ scratchRet m Sr x ∧ scratchRet m0 S x := fun {o n} ho ↦ by
    have e := fnat (o := o) (by omega)
    have hw : NoWrap (fr m0 o) n := by unfold NoWrap; rw [e]; omega
    refine ⟨hw, fun x hx ↦ ?_⟩
    rw [inRange_iff hw, e] at hx
    refine ⟨.inl ⟨H.stk.mpr (by omega), fun hp ↦ ?_⟩, fun hx' ↦ ?_, H.stkR.mpr (by omega)⟩
    · have := (H.pushes hS).mp hp
      omega
    · unfold scratchRet at hx'
      rw [inRange_iff (by rw [hbase]; omega), hbase] at hx'
      omega
  have hbuf : ∀ {r : BitVec 64 × Nat}, BufOk own r → NoWrap r.1 r.2 ∧ (∀ x, InRange r.1 r.2 x → Mine S a.ps own m0 x ∧ ¬ scratchRet m Sr x) ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ 8 ≤ r.1.toNat := fun {r} hr ↦ by
    obtain ⟨⟨n, h1, h2⟩, h3, h4⟩ := hr
    have hl := h.la.2.2 _ (h.own.live _ h2)
    have hw : NoWrap r.1 r.2 := by have := hl.2.1; unfold NoWrap at this ⊢; simp only at this; omega
    have hin : ∀ x, InRange r.1 r.2 x → InRange r.1 n x := fun x hx ↦ Nat.lt_of_lt_of_le hx h1
    refine ⟨hw, fun x hx ↦ ⟨.inr (.inr ⟨_, h2, hin x hx⟩), fun hx' ↦ h.own_stk H h2 (hin x hx) (stk_ret H (h.callee_ret H h8 hSf hx'))⟩, Apart.sub (h.own.stack _ h2).2 h1 (Nat.le_refl _), ?_⟩
    have : r.1.toNat ≠ 0 := fun he ↦ hl.2.2.1 (BitVec.eq_of_toNat_eq he)
    omega
  have hlent : Lent S Sr a.ps own m0 m ((openArgs m0 b poly cols level q qs).regions m) := fun r hr ↦ by
    rw [hrs] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hx := hfr (o := 3136) (n := 48) (by decide)
      exact ⟨hx.1, fun x hq ↦ ⟨(hx.2 x hq).1, (hx.2 x hq).2.1⟩⟩
    · have hx := hfr (o := 1680) (n := witnessBytes) (by decide)
      exact ⟨hx.1, fun x hq ↦ ⟨(hx.2 x hq).1, (hx.2 x hq).2.1⟩⟩
    · exact ⟨(hbuf hqb).1, (hbuf hqb).2.1⟩
    · exact ⟨by show (8#64).toNat + 0 ≤ 2 ^ 64; decide, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩
    all_goals exact ⟨(hbuf (hregs _ (by simp))).1, (hbuf (hregs _ (by simp))).2.1⟩
  have hpair : ((openArgs m0 b poly cols level q qs).regions m).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    have e1 := fnat (o := 3136) (by decide)
    have e2 := fnat (o := 1680) (by decide)
    have hb0 := H.sub (n := S) (Nat.le_refl _)
    have fb : ∀ {o n : Nat} {r : BitVec 64 × Nat}, o + n ≤ recFrame → BufOk own r → Apart (fr m0 o) n r.1 r.2 := fun {o n r} ho hr ↦ by
      have h1 := (hbuf hr).2.2.1
      have e := fnat (o := o) (by omega)
      unfold Apart at h1 ⊢
      rw [hb0] at h1
      rw [e]
      omega
    have eb : ∀ {r : BitVec 64 × Nat}, BufOk own r → Apart (8#64) 0 r.1 r.2 := fun hr ↦ .inl (hbuf hr).2.2.2
    have be : ∀ {r : BitVec 64 × Nat}, BufOk own r → Apart r.1 r.2 (8#64) 0 := fun hr ↦ .inr (hbuf hr).2.2.2
    have fe : ∀ {o n : Nat}, o < recFrame → Apart (fr m0 o) n (8#64) 0 := fun {o n} ho ↦ .inr (by
      have e := fnat (o := o) (by omega)
      show 8 + 0 ≤ (fr m0 o).toNat
      rw [e]
      omega)
    rw [hrs]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbN
    obtain ⟨⟨q1, q2, q3, q4⟩, hbN⟩ := hbN
    have c0 := hregs cw (by simp)
    have c1 := hregs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have c2 := hregs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have c3 := hregs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, fb (by decide) hqb, fe (by decide), fb (by decide) c0, fb (by decide) c1, fb (by decide) c2, fb (by decide) c3⟩,
      ⟨fb (by decide) hqb, fe (by decide), fb (by decide) c0, fb (by decide) c1, fb (by decide) c2, fb (by decide) c3⟩, ⟨be hqb, q1, q2, q3, q4⟩, ⟨eb c0, eb c1, eb c2, eb c3⟩, hbN⟩
    unfold Apart
    rw [e1, e2]
    omega
  have hzero : ∀ r ∈ (openArgs m0 b poly cols level q qs).regions m, r.2 = 0 → r = (8#64, 0) := fun r hr h0 ↦ by
    rw [hrs] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h0 (Nat.succ_ne_zero 47)
    · exact absurd h0 (Nat.succ_ne_zero 175)
    · exact absurd h0 (Nat.ne_of_gt hqb.2.2)
    · rfl
    all_goals exact absurd h0 (Nat.ne_of_gt (hregs _ (by simp)).2.2)
  -- The read-only data.
  have R := R0.sub (ts' := tableRegions openTables) fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, openTables_sub ht, rfl⟩))
  have roSub : ∀ r ∈ openRo, r ∈ readOnly := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ (by
    unfold openRo at hr
    unfold recRo
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.elim .inl (fun h ↦ .inr (.inl h))
    · refine List.mem_append_right _ ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), rfl⟩, rfl⟩))
  have RO := R0.sub roSub
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ openRo := List.mem_append_left _ List.mem_cons_self
  have idx2 : (addrOf scratchTlsIndexLabel, 16) ∈ openRo := List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, -, -, -, ⟨hpf, -, htab, -, -, -, hvt, hix1, hix2, -, -⟩, -⟩ := hE.pre
  obtain ⟨-, -, -, -, -, hsx, -, -, -, hdt, -⟩ := hE.jobs
  have hix : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := ⟨hix1, (RO.off _ idx1).1.1, hix2⟩
  have hitd : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ hI.inTaskOff (.inl hx)
  have hit := h.task_now H hitd h8 hSf
  have hlz : ∀ {t n : Nat}, 8 ≤ t → t + n ≤ 2 ^ 64 → True := fun _ _ ↦ trivial
  have vsub : ∀ r ∈ vtableRegions (dispatchVtables rowsVtables), r ∈ openRo := fun r hr ↦ List.mem_append_right _ hr
  exact
    { rt := h.rtPre H h8 hSf
      rule := h.rule H (by decide) (by omega)
      ready := h.ready
      rsi := hsi
      rdx := hdx
      rcx := hcx
      some := by
        rintro rfl
        exact absurd hqb.2.2 (by simp)
      queries := hq
      rows := hqs
      witness :=
        { codeword := hw0 ▸ hc.1.2.1
          tag := by
            have ht := hc.1.1
            obtain ⟨-, -, -, deep, maxG, -, -, -, -, hx⟩ := hc.1.2.1
            rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
            · exact .inl h0
            · exact .inr h0
            · rw [usize_word h0] at ht
              omega
          sub := hw0 ▸ hc.2.2.2.2.2.2
          ntt := hc.1.2.2.1
          tree := hc.1.2.2.2
          lanes := by
            have := ProverAsm.Bus.X64.usizeAt_of_wordAt hlanes (Nat.pow_lt_pow_right (by decide) (by omega))
            rw [hf] at this
            rw [show off (openArgs m0 b poly cols level q qs).w 168 = fr m0 1848 from (fr_off 1680 168).symm]
            exact this
          mapped := fun i hi ↦ h.stk_map H (((hfr (o := 1680) (n := witnessBytes) (by decide)).2 _ (inRange_lt' hi)).2.2) }
      leaf := fun r _ ↦ by rw [← hw0]; exact leaf_eq _ _ _ _ _
      result := fun i hi ↦ by rw [hdi]; exact h.stk_map H (((hfr (o := 3136) (n := 48) (by decide)).2 _ (inRange_lt' hi)).2.2)
      high := by
        obtain ⟨⟨n, h1, h2⟩, -⟩ := hqb
        have := (h.la.2.2 _ (h.own.live _ h2)).2.2.2.2.2
        show q.toNat + 8 * qs.length < 2 ^ 64
        simp only at h1 this
        omega
      dim := hN
      fits := by
        have : 2 ^ (cols + level.logInvRate) ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) hN'
        show 48 * 2 ^ (cols + level.logInvRate) < 2 ^ 60
        omega
      few := by
        have : 2 ^ cutOf (cols + level.logInvRate) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by unfold cutOf; split <;> omega)
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hql this) (by decide)
      tables := R.tablesAt H h h8 hSf fun t ht ↦ htab t (openTables_sub ht)
      vtables := (RO.sub vsub).vtablesAt H h fun v hv ↦ hvt v (List.mem_append_left _ (List.mem_append_right _ hv))
      rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H h r) (h.panicSafe H r)
      apart := hlent.regionsRo H h hS h8 hSf (fun r hr h0 ↦ by
          obtain rfl := hzero r hr h0
          refine .inl ?_
          show 8 + 0 ≤ _
          rw [hbase]
          omega) hpair R (fun t ht ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact openTables_pos u hu) fun r hr h0 t ht ↦ by
          obtain rfl := hzero r hr h0
          refine .inr (hI.high t ?_)
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, openTables_sub hu, rfl⟩))
      scratches := hlent.scratchPre H h hS R
      panic := hlent.panicFree H h hS h8 hSf hpf.1.1 R
      shared := hlent.sharedApart H h hS h8 hSf R
      dispatch := (R0.sub (ts' := vtableRegions (dispatchVtables rowsVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) fun r hr ↦ roSub r ((List.mem_append.mp hr).elim (vsub r) fun hr ↦ by
          obtain rfl := List.mem_singleton.mp hr
          exact idx1)).inlineDispatch H h h8 hSf htb hix
      bytes := fun x hx ↦ by
        have hcell : Scratches.tbs { sc with lines := lines' } 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
        have hw48 : ∀ x, InRange (reg m .rdi) 48 x → scratchRet m0 S x ∧ x ≠ tb + addrOf inTaskDtpoffLabel := fun x hx ↦ by
          rw [hdi] at hx
          have := (hfr (o := 3136) (n := 48) (by decide)).2 x hx
          exact ⟨this.2.2, (h.mine H hS this.1).2.2.2.2⟩
        rw [hcell]
        rcases hx with hx | hx
        · have hx : x = tb + addrOf inTaskDtpoffLabel := by rw [hx]; show sc.tbs 0 + _ = _; rw [htb]
          subst hx
          refine ⟨hit.1, hit.2.1, ?_, hit.2.2.1, hit.2.2.2.1, fun hx ↦ (hw48 _ hx).2 rfl, hit.2.2.2.2⟩
          exact hI.inTaskGot
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := RO.now H h hx
          refine ⟨h2, h3, fun l hl i hi hin ↦ ?_, fun hx' ↦ h6 (stk_ret H (h.callee_ret H h8 hSf hx')), h4, fun hx' ↦ h6 (hw48 x hx').1, h5⟩
          obtain ⟨r, hr, hq⟩ := hx
          exact (RO.off r hr).2 l hl i hi (eq_one hin ▸ hq)
      inTask := fun hx ↦ by
        have e : Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := by show sc.tbs 0 + _ = _; rw [htb]
        rw [e] at hx
        obtain ⟨r, hr, hin⟩ := hx
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact (hlent.now H h hS ⟨r, hr, hin⟩).2.2.2.2.1 rfl
          · exact (R.free _ ⟨r, hr, hin⟩).2.2.2 rfl
        · exact (RO.free _ ⟨r, hr, hin⟩).2.2.2 rfl
      inTaskRo := fun _ ↦ by
        show ¬ ThreadRo (sc.tbs 0 + _)
        rw [htb]
        exact hI.inTaskRo
      index := ⟨RO.tlsIndexAt H h idx1 hix, RO.tlsIndexAt H h idx2 hsx⟩
      dtpoff := hdt }

end

end

end ProverAsm.Whir.Rec.OpenLater
