module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.CallFrame

/-!
# `next` (x86-64): the calls

- `at_push`, `at_growCall`: into the push, or the call of `grow_one`. `go_room`: from the names' length and capacity to one of them.
- `go_rehash`: the call of `reserve_rehash`, two segment ends. `go_absent` (`13`): it, or the room that the table has.
- `go_grow` (`24`): the call of `grow_one`, one segment end.
- `s_rehashed` (`14`), `s_grown` (`15`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy bucketAt)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

theorem μ_calls {g g' : Nat → BitVec 64} {d d' : MachineData} : μ 16 g' d' < μ 14 g d ∧ μ 24 g' d' < μ 14 g d ∧ μ 16 g' d' < μ 15 g d := by
  unfold μ; simp only [T]; omega

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region}
  {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {s : String} {hn : VecHdr}
  {ctrl : BitVec 64} {t : RawTable String Nat}

/-- **Into the push.** -/
theorem at_push (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + push.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A push 7 S lim0 = true) (hI : InsS c cur g st.data s hn c.names ctrl t)
    (hg : ∀ j < 38, gOf σ (A.envAt k g st.data) j = g j) (h49 : gOf σ (A.envAt k g st.data) 49 = BitVec.ofNat 64 c.names.length)
    (h63 : gOf σ (A.envAt k g st.data) 63 = hn.ptr + BitVec.ofNat 64 (24 * c.names.length)) (hlt : c.names.length < hn.cap.toNat) :
    c.x.At k cur (node 16) (fact c cur 16) (gOf σ (A.envAt k g st.data)) st' := by
  have hI' := hI.leaf he hA hrs hm (edgeOk2_within hok) (g' := gOf σ (A.envAt k g st.data)) fun j hj ↦ hg j (by omega)
  obtain ⟨w1, w2, w3⟩ := vec_win hI'.st hlt (B := push) (r := 7) (by decide)
  refine step1 (B := push) (P' := fact c cur 16) he rfl (by decide) rfl (al := [(nameAt (.var 49), 7, 0)]) rfl hA hm hpc hok hI'.base.bg
    hI'.st.held.own (by decide) (h63 ▸ w1) (h63 ▸ w2) (h63 ▸ w3) (fun q hq ↦ ?_) ⟨s, hn, ctrl, t, hI', hlt, h49⟩
  obtain rfl := List.mem_singleton.mp hq
  have b5 := Env.base_eq (base_at (B := push) (more := [(63, 24)]) rfl hI'.base.bg k st'.data (r := 5) (by decide) rfl)
  rw [base7 (B := push) (gh := 63) (n := 24) (tl := []) rfl, h63,
    name_eval (E := push.envAt k (gOf σ (A.envAt k g st.data)) st'.data) (i := .var 49) (load_wordAt' (by rw [b5]; exact hI'.st.vec.1.2.1)) h49]
  exact (BitVec.add_zero _).symm

/-- **To the push or the call of `grow_one`**, from the names' length and capacity. -/
theorem at_room (he : c.Entry) (hA : c.x.At k cur A P g st) (hrs : A.rs = baseRs ++ []) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hI : InsS c cur g st.data s hn c.names ctrl t)
    (hP : edgeOk2 (σPush (.load 5 16 8)) A push 7 S lim0 = true) (hG : edgeOk2 [(49, .load 5 16 8)] A growCall 7 S lim0 = true)
    (hc : (SBool.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8)).eval (A.envAt k g st.data) = false ∧ st'.pc = Host.addrOf (k + push.i) ∨
      (SBool.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8)).eval (A.envAt k g st.data) = true ∧ st'.pc = Host.addrOf (k + growCall.i)) :
    ∃ j g', (j = 16 ∨ j = 24) ∧ c.x.At k cur (node j) (fact c cur j) g' st' := by
  have b5 := Env.base_eq (base_at hrs hI.base.bg k st.data (r := 5) (by decide) rfl)
  have l16 : (A.envAt k g st.data).load 5 16 8 = BitVec.ofNat 64 c.names.length := load_word (by rw [b5]; exact hI.st.vec.1.2.2.1)
  have l0 : (A.envAt k g st.data).load 5 0 8 = hn.cap := load_wordAt' (by rw [b5, BitVec.add_zero]; exact hI.st.vec.1.1)
  have l8 : (A.envAt k g st.data).load 5 8 8 = hn.ptr := load_wordAt' (by rw [b5]; exact hI.st.vec.1.2.1)
  have hle : c.names.length ≤ hn.cap.toNat := hI.st.vec.1.2.2.2
  have hcl := hn.cap.isLt
  have he0 : (SBool.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8)).eval (A.envAt k g st.data) = decide (c.names.length = hn.cap.toNat) := by
    rw [eval_cmpEq]
    refine decide_eq_decide.mpr ?_
    show (A.envAt k g st.data).load 5 16 8 = (A.envAt k g st.data).load 5 0 8 ↔ _
    rw [l16, l0]
    exact ⟨fun h ↦ by rw [← h, toNat_of_ofNat rfl (by omega)], fun h ↦ BitVec.eq_of_toNat_eq (by rw [toNat_of_ofNat rfl (by omega), h])⟩
  rcases hc with ⟨hc, hpc⟩ | ⟨hc, hpc⟩
  · have hlt := of_decide_eq_false (he0.symm.trans hc)
    exact ⟨16, _, .inl rfl, at_push he hA hrs hm hpc hP hI (fun j hj ↦ gOf_lt (m := 38) (by simp [σPush]) hj _) l16
      (name_eval (E := A.envAt k g st.data) (i := .load 5 16 8) l8 l16) (by omega)⟩
  · have hfull := of_decide_eq_true (he0.symm.trans hc)
    have hI' := hI.leaf he hA hrs hm (edgeOk2_within hG) (g' := gOf [(49, .load 5 16 8)] (A.envAt k g st.data))
      fun j hj ↦ gOf_lt (m := 38) (by simp) (by omega) _
    exact ⟨24, _, .inr rfl, step0 (B := growCall) (P' := fact c cur 24) he rfl (by decide) rfl rfl hA hm hpc hG hI'.base.bg
      hI'.st.held.own ⟨s, hn, ctrl, t, hI', hfull, l16⟩⟩

/-- **After `reserve_rehash`** (`14`). -/
theorem s_rehashed (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 14) (fact c cur 14) g st) : Goal rt k c cur 14 g st := by
  replace hA : c.x.At k cur rehashed (fact c cur 14) g st := hA
  obtain ⟨s, hn, ctrl, t, hI⟩ := hA.at2.p
  have fin : ∀ {st' : MachineState}, (∃ j g', (j = 16 ∨ j = 24) ∧ c.x.At k cur (node j) (fact c cur j) g' st') →
      Eventually (c.x.tr rt cur) (fun st' ↦ Ret c cur st' ∨ ∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧
        μ j' g' st'.data < μ 14 g st.data) st' := fun ⟨j, g', hj, h⟩ ↦ by
    rcases hj with rfl | rfl
    · exact Goal.to (j := 14) h μ_calls.1
    · exact Goal.to (j := 14) h μ_calls.2.1
  refine hA.walk hp wRehashed ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hc := hc.1
    simp only at hc
    rw [eval_not, Bool.not_eq_true'] at hc
    exact fin (at_room he hA rfl hm hI ok_rehashed.1 ok_rehashed.2 (.inl ⟨hc, hpc⟩))
  · have hc := hc.1
    simp only at hc
    rw [eval_not, Bool.not_eq_false'] at hc
    exact fin (at_room he hA rfl hm hI ok_rehashed.1 ok_rehashed.2 (.inr ⟨hc, hpc⟩))

/-- **After `grow_one`** (`15`). -/
theorem s_grown (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 15) (fact c cur 15) g st) : Goal rt k c cur 15 g st := by
  replace hA : c.x.At k cur grown (fact c cur 15) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, hlt, h49⟩ := hA.at2.p
  have b5 := Env.base_eq (base_at (B := grown) (more := []) rfl hI.base.bg k st.data (r := 5) (by decide) rfl)
  refine hA.walk hp wGrown ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact Goal.to (j' := 16) (at_push (mA := []) he hA rfl hm hpc ok_grown hI (fun j hj ↦ gOf_lt (m := 38) (by simp) hj _) h49
    (name_eval (E := grown.envAt k g st.data) (i := .var 49) (load_wordAt' (by rw [b5]; exact hI.st.vec.1.2.1)) h49) hlt) μ_calls.2.2

/-- **The call of `reserve_rehash`.** -/
theorem go_rehash (he : c.Entry) (hR : StrRehashFn rt c.S tb stop) (hA : c.x.At k cur absent P g st) (hN : HName c cur g st.data s)
    (h36 : g 36 = BitVec.ofNat 64 (strFoldHash s)) (hno : nameMap c.names s = none) (h0 : c.h.t.growth = 0)
    (hm : Match (absent.envAt k g st.data) wAbsent.S0 st'.data) (hpc : st'.pc = Kraken.label! strRehashLabel)
    (hret : retOf st'.data = Host.addrOf (k + 281)) {n : Nat}
    (ih : ∀ cur' g' st2, c.x.At k cur' (node 14) (fact c cur' 14) g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 2) cur st' := by
  obtain ⟨r1, r2⟩ := call_absent
  have hbg := hN.1.base.bg
  have hN1 := hN.leaf hA (mA := []) rfl hm (callOk2_within ok_absent.1) (g' := g) fun _ _ ↦ rfl
  have hk1 := (leaf0 hA (mA := []) rfl hbg hm (callOk2_within ok_absent.1)).2
  have hst := hN1.1.st he
  have heq : cur = c.h.hn.block 24 ++ HashTable.block 24 c.h.ctrl c.h.t.mask := hst.eq
  have hsp : rspOf st'.data = c.x.base := by
    have := hm.regs .rsp _ r1
    rw [show (Sym.ptr 0 0).eval (absent.envAt k g st.data) = (absent.envAt k g st.data).base 0 + BitVec.ofInt 64 0 from rfl,
      Env.base_eq (base_at (B := absent) (more := []) rfl hbg k st.data (r := 0) (by decide) rfl)] at this
    exact this.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = c.a.map := (hm.regs .rdi _ r2).trans hbg.g22
  have hWm : ∀ q, InRange c.a.map 32 q → c.W q := fun q hq ↦ he.wr (c.a.map, 32) (by simp [nextObjs]) q hq
  have hp : cur.Perm (HashTable.block 24 c.h.ctrl c.h.t.mask ++ c.h.hn.block 24) := heq ▸ List.perm_append_comm
  obtain ⟨hfn, hin, hoff⟩ := call_pre he hA hst hk1 hsp hN1.1.base.df hWm hp (tbl_one _ _).1
  have hpre : RehashPre c.S c.N c.h.ctrl c.h.t (nameMap c.names) c.R (InRange c.a.map 32) (HashTable.block 24 c.h.ctrl c.h.t.mask) st'.data := by
    refine ⟨hfn, hdi ▸ hst.tbl, hst.rep, h0, hst.noDel, ?_, hdi ▸ he.objs.1 (c.a.map, 32) (by simp [nextObjs]), fun q hq ↦ hdi ▸ hq, rfl,
      he.names, he.empty, fun p hp ↦ ?_, fun b hb ↦ he.poolsR b (List.mem_cons_of_mem _ hb)⟩
    · have := items_le hst.rep
      have := he.fits
      omega
    · obtain ⟨p1, p2⟩ := he.pools p (List.mem_cons_of_mem _ hp)
      refine ⟨fun i hi ↦ ?_, p2⟩
      have hb := (he.poolsR _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))).2
      rw [hst.reads _ (.inl (hb _ (inRange_base_add hi)))]
      exact p1 i hi
  have hgo := (hR c.N c.h.ctrl c.h.t (nameMap c.names)).call (S := c.S + frameSize) (R := c.R) (W := c.W) (m := c.m0) (rest := c.h.hn.block 24)
    (End := fun cs st ↦ Ret c cs st) (k₂ := n) hpc hpre hin hoff fun cs' st2 q1 q2 q3 ⟨q4, ctrl', t', q5, q6, q7, q8, q9, q10, q11⟩ hf ↦ ?_
  · exact go_perm hp.symm hgo
  obtain ⟨f1, f2, f3, f4⟩ := call_after he hst.held hp hin.stack hWm hf q11 (q5 ▸ (tbl_one _ _).2 _)
  rw [hdi] at q6
  have hobj : ∀ {j' b m}, (baseList c)[j']? = some (b, m) → 4 ≠ j' → j' ∉ baseRo → (b, m) ∈ nextObjs c.it c.a →
      ∀ q, InRange b m q → st2.data.dmem.get? q = st'.data.dmem.get? q := fun hb hne hro hmem q hq ↦
    f3 q (he.wr _ hmem q hq) (obj_off he hb (j' := 4) rfl (Ne.symm hne) (.inl hro) hq)
  have hbg2 : BaseG c (gC [] [] [] (absent.envAt k g st.data) st2.data) := hbg.keep fun _ _ ↦ rfl
  have hperm : (cs' ++ c.h.hn.block 24).Perm (c.h.hn.block 24 ++ cs') := List.perm_append_comm
  have hheld2 : Held c (c.h.hn.block 24 ++ cs') st2.data.dmem :=
    ⟨f1.own.perm hperm, fun b hb ↦ f1.pos b (hperm.mem_iff.mpr hb), (hperm.pairwise_iff fun h ↦ h.symm).mp f1.apart⟩
  have hst2 : St c (c.h.hn.block 24 ++ cs') st2.data.dmem c.h.hn c.names ctrl' t' (nameMap c.names) :=
    ⟨by rw [q5], hheld2, fun q hq ↦ (f2 q hq).trans (hst.reads q hq),
      word_agree hst.flag (hobj (j' := 6) rfl (by decide) (by decide) (by simp [nextObjs])),
      hst.vec.agree (fun b hb ↦ (hheld2.own b (List.mem_append_left _ hb)).2.1) (hobj (j' := 5) rfl (by decide) (by decide) (by simp [nextObjs]))
        (fun q hq ↦ f2 q (.inl (he.names q hq))) f4, q6, q7, q9, fun h ↦ by omega⟩
  obtain ⟨-, i, j, x, hh, hnm⟩ := hN1
  refine go_perm hperm.symm (ih (c.h.hn.block 24 ++ cs') _ st2 (hA.call (NC.ok he) (B := rehashed) (P' := fact c (c.h.hn.block 24 ++ cs') 14) hm rfl
    ok_absent.1 (q1.trans hret) hsp q2 q3 hf (fun q hq ↦ ?_) rfl hbg.base rfl (show ∀ r < 7, r ∈ rehashed.ro ↔ r ∈ baseRo by decide) hbg2.base
    (cap_alias (B := rehashed) (more := []) rfl hbg2 k _) (align_ok he (base_at (B := rehashed) (more := []) rfl hbg2 k _ (r := 0) (by decide) rfl)
      (base_at (B := rehashed) (more := []) rfl hbg2 k _ (r := 2) (by decide) rfl))
    ⟨s, c.h.hn, ctrl', t', ⟨q4, hbg2⟩, ⟨i, j, x, hh.keep fun _ _ _ ↦ rfl, hnm.keep rfl rfl⟩, h36, hno, hst2, q8⟩))
  refine ⟨_, List.mem_singleton_self _, c.a.map, 32, base_at (B := absent) (more := []) rfl hbg k st.data (r := 4) (by decide) rfl, ?_⟩
  exact (inRange_iff (he.objs.1 (c.a.map, 32) (by simp [nextObjs]))).mp hq

/-- **The key not in the map** (`13`). -/
theorem go_absent (he : c.Entry) (hp : Placed code k) (hR : StrRehashFn rt c.S tb stop) (hA : c.x.At k cur (node 13) (fact c cur 13) g st)
    {n : Nat} (ih : ∀ cur' g' st2, c.x.At k cur' (node 14) (fact c cur' 14) g' st2 → GO rt tb stop c n cur' st2)
    (ih' : ∀ j g' st2, j = 16 ∨ j = 24 → c.x.At k cur (node j) (fact c cur j) g' st2 → GO rt tb stop c (n + 2) cur st2) :
    GO rt tb stop c (n + 2) cur st := by
  replace hA : c.x.At k cur absent (fact c cur 13) g st := hA
  obtain ⟨s, hN, h36, hno⟩ := hA.at2.p
  have hst := hN.1.st he
  have b4 := Env.base_eq (base_at (B := absent) (more := []) rfl hN.1.base.bg k st.data (r := 4) (by decide) rfl)
  have hgl : c.h.t.growth < 2 ^ 64 := Nat.lt_of_lt_of_le (word_lt hst.tbl.growth) (by decide)
  have l16 : (absent.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 c.h.t.growth := load_word (by rw [b4]; exact hst.tbl.growth)
  have hz : (SBool.cmp .eq .W64 (.load 4 16 8) (.lit 0)).eval (absent.envAt k g st.data) = decide (c.h.t.growth = 0) := by
    rw [eval_cmpEq]
    refine decide_eq_decide.mpr ?_
    show (absent.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 0 ↔ _
    rw [l16]
    exact ⟨fun h ↦ (toNat_of_ofNat rfl hgl).symm.trans (toNat_of_ofNat h (by decide)), fun h ↦ by rw [h]⟩
  have hI : 1 ≤ c.h.t.growth → InsS c cur g st.data s c.h.hn c.names c.h.ctrl c.h.t := fun h ↦ ⟨hN.1.base, hN.2, h36, hno, hst, h⟩
  refine .runs (hA.walk hp wAbsent ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  · exact go_rehash he hR hA hN h36 hno (of_decide_eq_true (hz.symm.trans hc.1)) hm hpc.1 hpc.2 ih
  · have h0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    obtain ⟨j, g', hj, h⟩ := at_room he hA rfl hm (hI (by omega)) ok_absent.2.2 ok_absent.2.1 (.inr ⟨hc.1, hpc⟩)
    exact ih' j g' st' hj h
  · have h0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    obtain ⟨j, g', hj, h⟩ := at_room he hA rfl hm (hI (by omega)) ok_absent.2.2 ok_absent.2.1 (.inl ⟨hc.1, hpc⟩)
    exact ih' j g' st' hj h

omit [Host] in
/-- A word at another place with the same bytes. -/
theorem word_copy {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, Eq.trans ?_ h.2⟩
  unfold wordOf
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  rw [he i (List.mem_range.mp hi)]

omit [Host] in
/-- **The names' entries after their block's move.** -/
theorem vec_copy {N : BitVec 64 → Prop} {d d' : DataMem} {p p' : BitVec 64} {n : Nat} {names : List (String × Nat)} (hlen : names.length ≤ n)
    (h : ∀ i (hi : i < names.length), NameIn N d (p + BitVec.ofNat 64 (24 * i)) names[i].1 ∧
      WordAt d (p + BitVec.ofNat 64 (24 * i) + 16#64) 8 names[i].2)
    (hc : ∀ i < 24 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hN : ∀ q, N q → d'.get? q = d.get? q) :
    ∀ i (hi : i < names.length), NameIn N d' (p' + BitVec.ofNat 64 (24 * i)) names[i].1 ∧
      WordAt d' (p' + BitVec.ofNat 64 (24 * i) + 16#64) 8 names[i].2 := fun i hi ↦ by
  have w : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) 8 v →
      WordAt d' (p' + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ word_copy hw fun j hj ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact hc _ (by omega)
  obtain ⟨⟨⟨q, w1, w2, hb, hnw⟩, q', w1', hr⟩, w3⟩ := h i hi
  obtain rfl := word_inj w1 w1'
  have w0 : WordAt d' (p' + BitVec.ofNat 64 (24 * i)) 8 q.toNat := by
    have := w (o := 0) (by decide) (by rw [BitVec.add_zero]; exact w1)
    rwa [BitVec.add_zero] at this
  exact ⟨⟨⟨q, w0, w (o := 8) (by decide) w2, fun l hl ↦ (hN _ (hr l (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hl))).trans (hb l hl),
    hnw⟩, q, w0, hr⟩, w (o := 16) (by decide) w3⟩

/-- **The call of `grow_one`** (`24`). -/
theorem go_grow (he : c.Entry) (hp : Placed code k) (hG : GrowOneFn rt c.S tb stop) (hA : c.x.At k cur (node 24) (fact c cur 24) g st) {n : Nat}
    (ih : ∀ cur' g' st2, c.x.At k cur' (node 15) (fact c cur' 15) g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 1) cur st := by
  replace hA : c.x.At k cur growCall (fact c cur 24) g st := hA
  obtain ⟨s, hn, ctrl, t, hI0, hfull, h49⟩ := hA.at2.p
  have hbg := hI0.base.bg
  refine .runs (hA.walk hp wGrowCall ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  obtain ⟨r1, r2⟩ := call_grow
  have hI := hI0.leaf he hA (mA := []) rfl hm (callOk2_within ok_growCall) (g' := g) fun _ _ ↦ rfl
  have hk1 := (leaf0 hA (mA := []) rfl hbg hm (callOk2_within ok_growCall)).2
  have hst := hI.st
  have hsp : rspOf st'.data = c.x.base := by
    have := hm.regs .rsp _ r1
    rw [show (Sym.ptr 0 0).eval (growCall.envAt k g st.data) = (growCall.envAt k g st.data).base 0 + BitVec.ofInt 64 0 from rfl,
      Env.base_eq (base_at (B := growCall) (more := []) rfl hbg k st.data (r := 0) (by decide) rfl)] at this
    exact this.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = c.a.names := (hm.regs .rdi _ r2).trans hbg.g23
  have hnd : ∀ {q}, InRange c.a.names 16 q → InRange c.a.names 24 q := fun hq ↦ Nat.lt_trans hq (by decide)
  have hWm : ∀ q, InRange c.a.names 16 q → c.W q := fun q hq ↦ he.wr (c.a.names, 24) (by simp [nextObjs]) q (hnd hq)
  have hp : cur.Perm (hn.block 24 ++ HashTable.block 24 ctrl t.mask) := hst.eq ▸ .refl _
  obtain ⟨hfn, hin, hoff⟩ := call_pre he hA hst hk1 hsp hI.base.df hWm hp (vec_one _).1
  have hnw24 : NoWrap c.a.names 24 := he.objs.1 (c.a.names, 24) (by simp [nextObjs])
  have hlen : c.names.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) he.fits
  have hpre : GrowPre c.S hn c.R (InRange c.a.names 16) (hn.block 24) st'.data :=
    ⟨hfn, hdi ▸ hst.vec.1.1, hdi ▸ hst.vec.1.2.1, hdi ▸ (by unfold NoWrap at *; omega), fun q hq ↦ hdi ▸ hq, rfl, by omega⟩
  have hgo := (hG hn).call (S := c.S + frameSize) (R := c.R) (W := c.W) (m := c.m0) (rest := HashTable.block 24 ctrl t.mask)
    (End := fun cs st ↦ Ret c cs st) (k₂ := n) hpc.1 hpre hin hoff fun cs' st2 q1 q2 q3 ⟨q4, h', q5, q6, q7, q8, _, q9, q10⟩ hf ↦ ?_
  · exact go_perm hp.symm hgo
  obtain ⟨f1, f2, f3, f4⟩ := call_after he hst.held hp hin.stack hWm hf q9 (q5 ▸ (vec_one _).2 _)
  rw [hdi] at q7 q8
  have hobj : ∀ {j' b m}, (baseList c)[j']? = some (b, m) → 5 ≠ j' → j' ∉ baseRo → (b, m) ∈ nextObjs c.it c.a →
      ∀ q, InRange b m q → st2.data.dmem.get? q = st'.data.dmem.get? q := fun hb hne hro hmem q hq ↦
    f3 q (he.wr _ hmem q hq) fun h ↦ obj_off he hb (j' := 5) rfl (Ne.symm hne) (.inl hro) hq (hnd h)
  have hbg2 : BaseG c (gC [] [] [] (growCall.envAt k g st.data) st2.data) := hbg.keep fun _ _ ↦ rfl
  have hR2 : ∀ q, c.N q → st2.data.dmem.get? q = st'.data.dmem.get? q := fun q hq ↦ f2 q (.inl (he.names q hq))
  have hbytes : ∀ i < 24 * hn.cap.toNat, st2.data.dmem.get? (h'.ptr + BitVec.ofNat 64 i) = st'.data.dmem.get? (hn.ptr + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
    have h1 := q10 i (by simpa [NativeRustcX64.bytesOf] using hi)
    rw [h1]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hb : (hn.ptr, 24 * hn.cap.toNat) ∈ cur := by
      rw [hst.eq]
      refine List.mem_append_left _ ?_
      have h0 : hn.cap ≠ 0 := fun h ↦ by rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)
      simp only [VecHdr.block, h0, ↓reduceIte]
      exact List.mem_singleton_self _
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hst.held.own _ hb).1 i hi)
    rw [hb]
    rfl
  have hvec : VecP c st2.data.dmem h' c.names := by
    refine ⟨⟨q7, q8, word_agree hst.vec.1.2.2.1 fun q hq ↦ f3 q (he.wr (c.a.names, 24) (by simp [nextObjs]) q (inRange_sub (N := 24) hq (by decide)
      (by decide))) fun h ↦ ?_, by omega⟩, by omega, vec_copy (n := hn.cap.toNat) (by omega) hst.vec.2.2 hbytes hR2⟩
    have := off_meet (N := 24) (a := 0) (by rwa [BitVec.add_zero]) hq (by decide) (by decide) (by decide)
    omega
  have hst2 : St c (cs' ++ HashTable.block 24 ctrl t.mask) st2.data.dmem h' c.names ctrl t (nameMap c.names) :=
    ⟨by rw [q5], f1, fun q hq ↦ (f2 q hq).trans (hst.reads q hq),
      word_agree hst.flag (hobj (j' := 6) rfl (by decide) (by decide) (by simp [nextObjs])), hvec,
      tbl_agree hst.tbl hst.rep (fun b hb ↦ (f1.own b (List.mem_append_right _ hb)).2.1)
        (hobj (j' := 4) rfl (by decide) (by decide) (by simp [nextObjs])) hR2 f4 fun h0 q hq ↦ by
          obtain ⟨e1, e2⟩ := hst.empty h0
          exact f2 q (.inl ((he.empty e2).2 q (e1 ▸ hq))), hst.rep, hst.noDel, hst.empty⟩
  obtain ⟨-, ⟨i, j, x, hh, hnm⟩, h36, hno, -, hroom⟩ := hI
  refine ih _ _ st2 (hA.call (NC.ok he) (B := grown) (P' := fact c (cs' ++ HashTable.block 24 ctrl t.mask) 15) hm rfl
    ok_growCall (q1.trans hpc.2) hsp q2 q3 hf (fun q hq ↦ ?_) rfl hbg.base rfl (show ∀ r < 7, r ∈ grown.ro ↔ r ∈ baseRo by decide) hbg2.base
    (cap_alias (B := grown) (more := []) rfl hbg2 k _) (align_ok he (base_at (B := grown) (more := []) rfl hbg2 k _ (r := 0) (by decide) rfl)
      (base_at (B := grown) (more := []) rfl hbg2 k _ (r := 2) (by decide) rfl))
    ⟨s, h', ctrl, t, ⟨⟨q4, hbg2⟩, ⟨i, j, x, hh.keep fun _ _ _ ↦ rfl, hnm.keep rfl rfl⟩, h36, hno, hst2, hroom⟩, by omega, h49⟩)
  refine ⟨_, List.mem_singleton_self _, c.a.names, 24, base_at (B := growCall) (more := []) rfl hbg k st.data (r := 5) (by decide) rfl, ?_⟩
  have := (inRange_iff (n := 16) (by unfold NoWrap at *; omega)).mp hq
  exact this

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
