import StagedReader
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Infer105

theorem cut0 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/0.cert"

theorem cut1 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/1.cert"

theorem cut2 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 14 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/2.cert"

theorem cut3 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/3.cert"

theorem cut4 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/4.cert"

theorem cut5 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 14 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/5.cert"

theorem cut6 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 14 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/6.cert"

theorem cut7 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 14 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/7.cert"

theorem cut8 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 13 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 15 → x.q 905=x.q 14 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 14 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/8.cert"

theorem cut9 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/9.cert"

theorem cut10 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/10.cert"

theorem cut11 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 15 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/11.cert"

theorem cut12 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/12.cert"

theorem cut13 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/13.cert"

theorem cut14 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 15 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/14.cert"

theorem cut15 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 15 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 11 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/15.cert"

theorem cut16 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 15 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 12 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/16.cert"

theorem cut17 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 13 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 14 → x.q 905=x.q 15 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 13 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 13 → x.q 1243=x.q 15 → x.q 66=x.q 13 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/17.cert"

theorem cut18 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/18.cert"

theorem cut19 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/19.cert"

theorem cut20 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 11 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 13 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/20.cert"

theorem cut21 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/21.cert"

theorem cut22 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/22.cert"

theorem cut23 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 12 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 13 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/23.cert"

theorem cut24 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 13 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/24.cert"

theorem cut25 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 13 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/25.cert"

theorem cut26 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 14 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 15 → x.q 905=x.q 13 → x.q 374=x.q 15 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 15 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 13 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/26.cert"

theorem cut27 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/27.cert"

theorem cut28 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/28.cert"

theorem cut29 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 15 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/29.cert"

theorem cut30 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/30.cert"

theorem cut31 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/31.cert"

theorem cut32 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 15 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/32.cert"

theorem cut33 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 15 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 11 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/33.cert"

theorem cut34 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 15 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 12 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/34.cert"

theorem cut35 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 15 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 15 → x.q 412=x.q 14 → x.q 85=x.q 15 → x.q 86=x.q 15 → x.q 904=x.q 13 → x.q 905=x.q 15 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 14 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 14 → x.q 1243=x.q 15 → x.q 66=x.q 14 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 15 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/35.cert"

theorem cut36 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/36.cert"

theorem cut37 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/37.cert"

theorem cut38 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 11 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 13 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/38.cert"

theorem cut39 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/39.cert"

theorem cut40 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/40.cert"

theorem cut41 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 12 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 13 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/41.cert"

theorem cut42 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 13 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/42.cert"

theorem cut43 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 13 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/43.cert"

theorem cut44 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 13 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 13 → x.q 412=x.q 15 → x.q 85=x.q 13 → x.q 86=x.q 13 → x.q 904=x.q 14 → x.q 905=x.q 13 → x.q 374=x.q 14 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 14 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 13 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 13 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/44.cert"

theorem cut45 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/45.cert"

theorem cut46 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/46.cert"

theorem cut47 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 11 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 14 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/47.cert"

theorem cut48 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/48.cert"

theorem cut49 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/49.cert"

theorem cut50 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 12 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 14 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/50.cert"

theorem cut51 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 14 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 11 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/51.cert"

theorem cut52 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 14 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 12 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/52.cert"

theorem cut53 (x : Context) : x.q 17=x.q 11 → x.q 18=x.q 11 → x.q 1233=x.q 11 → x.q 1234=x.q 14 → x.q 372=x.q 6 → x.q 373=x.q 8 → x.q 77=x.q 6 → x.q 78=x.q 6 → x.q 411=x.q 14 → x.q 412=x.q 15 → x.q 85=x.q 14 → x.q 86=x.q 14 → x.q 904=x.q 13 → x.q 905=x.q 14 → x.q 374=x.q 13 → x.q 375=x.q 3 → x.q 1441=x.q 2 → x.q 1442=x.q 7 → x.q 377=x.q 2 → x.q 378=x.q 3 → x.q 59=x.q 10 → x.q 60=x.q 10 → x.q 1241=x.q 10 → x.q 1242=x.q 15 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 32=x.q 1 → x.q 33=x.q 1 → x.q 34=x.q 4 → x.q 35=x.q 9 → x.q 1396=x.q 4 → x.q 1397=x.q 4 → x.q 35=x.q 9 → x.q 36=x.q 6 → x.q 56=x.q 9 → x.q 57=x.q 5 → x.q 1444=x.q 7 → x.q 1445=x.q 7 → x.q 1435=x.q 7 → x.q 1436=x.q 3 → x.q 1232=x.q 8 → x.q 1233=x.q 11 → x.q 373=x.q 8 → x.q 374=x.q 13 → x.q 1240=x.q 5 → x.q 1241=x.q 10 → x.q 1401=x.q 5 → x.q 1402=x.q 5 → x.q 1242=x.q 15 → x.q 1243=x.q 14 → x.q 66=x.q 15 → x.q 67=x.q 1 → x.q 1449=x.q 12 → x.q 410=x.q 12 → x.q 411=x.q 14 → x.q 1439=x.q 3 → x.q 1440=x.q 0 → x.q 401=x.q 3 → x.q 402=x.q 3 → x.q 1440=x.q 0 → x.q 1441=x.q 2 → x.q 1448=x.q 0 → x.q 1449=x.q 12 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/53.cert"

theorem cut54 (x : Context) : x.q 18=x.q 10 → x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/54.cert"

theorem cut55 (x : Context) : x.q 18=x.q 11 → x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/55.cert"

theorem cut56 (x : Context) : x.q 18=x.q 14 → x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/56.cert"

theorem cut57 (x : Context) : x.q 18=x.q 15 → x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/57.cert"

theorem cut58 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/58.cert"

theorem cut59 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/59.cert"

theorem cut60 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/60.cert"

theorem cut61 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 14 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/61.cert"

theorem cut62 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 15 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/62.cert"

theorem cut63 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/63.cert"

theorem cut64 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1224=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/64.cert"

theorem cut65 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1224=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/65.cert"

theorem cut66 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/66.cert"

theorem cut67 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/67.cert"

theorem cut68 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/68.cert"

theorem cut69 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/69.cert"

theorem cut70 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 14 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/70.cert"

theorem cut71 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 15 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/71.cert"

theorem cut72 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/72.cert"

theorem cut73 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/73.cert"

theorem cut74 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/74.cert"

theorem cut75 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/75.cert"

theorem cut76 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/76.cert"

theorem cut77 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/77.cert"

theorem cut78 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/78.cert"

theorem cut79 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/79.cert"

theorem cut80 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/80.cert"

theorem cut81 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/81.cert"

theorem cut82 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/82.cert"

theorem cut83 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/83.cert"

theorem cut84 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/84.cert"

theorem cut85 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1224=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/85.cert"

theorem cut86 (x : Context) : x.q 18=x.q 10 → x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/86.cert"

theorem cut87 (x : Context) : x.q 18=x.q 11 → x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/87.cert"

theorem cut88 (x : Context) : x.q 18=x.q 13 → x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/88.cert"

theorem cut89 (x : Context) : x.q 18=x.q 15 → x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/89.cert"

theorem cut90 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/90.cert"

theorem cut91 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/91.cert"

theorem cut92 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/92.cert"

theorem cut93 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 13 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/93.cert"

theorem cut94 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 15 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/94.cert"

theorem cut95 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/95.cert"

theorem cut96 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1224=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/96.cert"

theorem cut97 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/97.cert"

theorem cut98 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/98.cert"

theorem cut99 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/99.cert"

theorem cut100 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 13 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/100.cert"

theorem cut101 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 15 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/101.cert"

theorem cut102 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/102.cert"

theorem cut103 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/103.cert"

theorem cut104 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/104.cert"

theorem cut105 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/105.cert"

theorem cut106 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/106.cert"

theorem cut107 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/107.cert"

theorem cut108 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/108.cert"

theorem cut109 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/109.cert"

theorem cut110 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/110.cert"

theorem cut111 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/111.cert"

theorem cut112 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/112.cert"

theorem cut113 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/113.cert"

theorem cut114 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/114.cert"

theorem cut115 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/115.cert"

theorem cut116 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1224=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/116.cert"

theorem cut117 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1224=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/117.cert"

theorem cut118 (x : Context) : x.q 18=x.q 10 → x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/118.cert"

theorem cut119 (x : Context) : x.q 18=x.q 11 → x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/119.cert"

theorem cut120 (x : Context) : x.q 18=x.q 13 → x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/120.cert"

theorem cut121 (x : Context) : x.q 18=x.q 14 → x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/121.cert"

theorem cut122 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → x.q 1436=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/122.cert"

theorem cut123 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1407=x.q 1 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/123.cert"

theorem cut124 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/124.cert"

theorem cut125 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 13 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/125.cert"

theorem cut126 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1395=x.q 14 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/126.cert"

theorem cut127 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/127.cert"

theorem cut128 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 908=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/128.cert"

theorem cut129 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/129.cert"

theorem cut130 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 13 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/130.cert"

theorem cut131 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 14 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/131.cert"

theorem cut132 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/132.cert"

theorem cut133 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/133.cert"

theorem cut134 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/134.cert"

theorem cut135 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/135.cert"

theorem cut136 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/136.cert"

theorem cut137 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/137.cert"

theorem cut138 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/138.cert"

theorem cut139 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/139.cert"

theorem cut140 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/140.cert"

theorem cut141 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/141.cert"

theorem cut142 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/142.cert"

theorem cut143 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/143.cert"

theorem cut144 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/144.cert"

theorem cut145 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/145.cert"

theorem cut146 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/146.cert"

theorem cut147 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/147.cert"

theorem cut148 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/148.cert"

theorem cut149 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/149.cert"

theorem cut150 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/150.cert"

theorem cut151 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/151.cert"

theorem cut152 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/152.cert"

theorem cut153 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/153.cert"

theorem cut154 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/154.cert"

theorem cut155 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/155.cert"

theorem cut156 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/156.cert"

theorem cut157 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/157.cert"

theorem cut158 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/158.cert"

theorem cut159 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/159.cert"

theorem cut160 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/160.cert"

theorem cut161 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/161.cert"

theorem cut162 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/162.cert"

theorem cut163 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/163.cert"

theorem cut164 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/164.cert"

theorem cut165 (x : Context) : x.q 24=x.q 15 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/165.cert"

theorem cut166 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/166.cert"

theorem cut167 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/167.cert"

theorem cut168 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 15 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/168.cert"

theorem cut169 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/169.cert"

theorem cut170 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/170.cert"

theorem cut171 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/171.cert"

theorem cut172 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/172.cert"

theorem cut173 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/173.cert"

theorem cut174 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/174.cert"

theorem cut175 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/175.cert"

theorem cut176 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/176.cert"

theorem cut177 (x : Context) : x.q 24=x.q 13 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/177.cert"

theorem cut178 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/178.cert"

theorem cut179 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/179.cert"

theorem cut180 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 13 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/180.cert"

theorem cut181 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 72=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/181.cert"

theorem cut182 (x : Context) : x.q 24=x.q 14 → x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/182.cert"

theorem cut183 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/183.cert"

theorem cut184 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1395=x.q 1 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/184.cert"

theorem cut185 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 411=x.q 14 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/185.cert"

theorem cut186 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/186.cert"

theorem cut187 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/187.cert"

theorem cut188 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/188.cert"

theorem cut189 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/189.cert"

theorem cut190 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → x.q 1398=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/190.cert"

theorem cut191 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/191.cert"

theorem cut192 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/192.cert"

theorem cut193 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/193.cert"

theorem cut194 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → x.q 1237=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/194.cert"

theorem cut195 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → x.q 1237=x.q 4 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/195.cert"

theorem cut196 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → x.q 1237=x.q 4 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/196.cert"

theorem cut197 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → x.q 1237=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/197.cert"

theorem cut198 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/198.cert"

theorem cut199 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → x.q 1237=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/199.cert"

theorem cut200 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → x.q 1237=x.q 4 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/200.cert"

theorem cut201 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → x.q 1237=x.q 4 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/201.cert"

theorem cut202 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → x.q 1237=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/202.cert"

theorem cut203 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/203.cert"

theorem cut204 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → x.q 1237=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/204.cert"

theorem cut205 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → x.q 1237=x.q 4 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/205.cert"

theorem cut206 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → x.q 1237=x.q 4 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/206.cert"

theorem cut207 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → x.q 1237=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/207.cert"

theorem cut208 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/208.cert"

theorem cut209 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/209.cert"

theorem cut210 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 13 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/210.cert"

theorem cut211 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 13 → x.q 1228=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/211.cert"

theorem cut212 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 13 → x.q 1228=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/212.cert"

theorem cut213 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/213.cert"

theorem cut214 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 14 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/214.cert"

theorem cut215 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 14 → x.q 1228=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/215.cert"

theorem cut216 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 14 → x.q 1228=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/216.cert"

theorem cut217 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/217.cert"

theorem cut218 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 15 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/218.cert"

theorem cut219 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 15 → x.q 1228=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/219.cert"

theorem cut220 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 15 → x.q 1228=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/220.cert"

theorem cut221 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/221.cert"

theorem cut222 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/222.cert"

theorem cut223 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/223.cert"

theorem cut224 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/224.cert"

theorem cut225 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/225.cert"

theorem cut226 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/226.cert"

theorem cut227 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 13 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/227.cert"

theorem cut228 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 13 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/228.cert"

theorem cut229 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 13 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/229.cert"

theorem cut230 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/230.cert"

theorem cut231 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 14 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/231.cert"

theorem cut232 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 14 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/232.cert"

theorem cut233 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 14 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/233.cert"

theorem cut234 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/234.cert"

theorem cut235 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 15 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/235.cert"

theorem cut236 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 15 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/236.cert"

theorem cut237 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 15 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/237.cert"

theorem cut238 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/238.cert"

theorem cut239 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/239.cert"

theorem cut240 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/240.cert"

theorem cut241 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/241.cert"

theorem cut242 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/242.cert"

theorem cut243 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/243.cert"

theorem cut244 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/244.cert"

theorem cut245 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/245.cert"

theorem cut246 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/246.cert"

theorem cut247 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/247.cert"

theorem cut248 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/248.cert"

theorem cut249 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/249.cert"

theorem cut250 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/250.cert"

theorem cut251 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → x.q 394=x.q 0 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/251.cert"

theorem cut252 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 13 → x.q 394=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/252.cert"

theorem cut253 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 13 → x.q 394=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/253.cert"

theorem cut254 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/254.cert"

theorem cut255 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/255.cert"

theorem cut256 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/256.cert"

theorem cut257 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/257.cert"

theorem cut258 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/258.cert"

theorem cut259 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/259.cert"

theorem cut260 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/260.cert"

theorem cut261 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/261.cert"

theorem cut262 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → x.q 394=x.q 0 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/262.cert"

theorem cut263 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 14 → x.q 394=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/263.cert"

theorem cut264 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 14 → x.q 394=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/264.cert"

theorem cut265 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/265.cert"

theorem cut266 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/266.cert"

theorem cut267 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/267.cert"

theorem cut268 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/268.cert"

theorem cut269 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/269.cert"

theorem cut270 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/270.cert"

theorem cut271 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/271.cert"

theorem cut272 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/272.cert"

theorem cut273 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → x.q 394=x.q 0 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/273.cert"

theorem cut274 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 15 → x.q 394=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/274.cert"

theorem cut275 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 375=x.q 15 → x.q 394=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/275.cert"

theorem cut276 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/276.cert"

theorem cut277 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/277.cert"

theorem cut278 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/278.cert"

theorem cut279 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/279.cert"

theorem cut280 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/280.cert"

theorem cut281 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/281.cert"

theorem cut282 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/282.cert"

theorem cut283 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/283.cert"

theorem cut284 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/284.cert"

theorem cut285 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/285.cert"

theorem cut286 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/286.cert"

theorem cut287 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/287.cert"

theorem cut288 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/288.cert"

theorem cut289 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/289.cert"

theorem cut290 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/290.cert"

theorem cut291 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/291.cert"

theorem cut292 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/292.cert"

theorem cut293 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/293.cert"

theorem cut294 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/294.cert"

theorem cut295 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/295.cert"

theorem cut296 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/296.cert"

theorem cut297 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/297.cert"

theorem cut298 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/298.cert"

theorem cut299 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/299.cert"

theorem cut300 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/300.cert"

theorem cut301 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/301.cert"

theorem cut302 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/302.cert"

theorem cut303 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/303.cert"

theorem cut304 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/304.cert"

theorem cut305 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/305.cert"

theorem cut306 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/306.cert"

theorem cut307 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/307.cert"

theorem cut308 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/308.cert"

theorem cut309 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/309.cert"

theorem cut310 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1227=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/310.cert"

theorem cut311 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/311.cert"

theorem cut312 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/312.cert"

theorem cut313 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → x.q 74=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/313.cert"

theorem cut314 (x : Context) : x.q 32=x.q 1 → x.q 39=x.q 11 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/314.cert"

theorem cut315 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/315.cert"

theorem cut316 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/316.cert"

theorem cut317 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/317.cert"

theorem cut318 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/318.cert"

theorem cut319 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/319.cert"

theorem cut320 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/320.cert"

theorem cut321 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/321.cert"

theorem cut322 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/322.cert"

theorem cut323 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/323.cert"

theorem cut324 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/324.cert"

theorem cut325 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/325.cert"

theorem cut326 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/326.cert"

theorem cut327 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/327.cert"

theorem cut328 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/328.cert"

theorem cut329 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/329.cert"

theorem cut330 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/330.cert"

theorem cut331 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/331.cert"

theorem cut332 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/332.cert"

theorem cut333 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/333.cert"

theorem cut334 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/334.cert"

theorem cut335 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/335.cert"

theorem cut336 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/336.cert"

theorem cut337 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/337.cert"

theorem cut338 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/338.cert"

theorem cut339 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → x.q 74=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/339.cert"

theorem cut340 (x : Context) : x.q 32=x.q 13 → x.q 39=x.q 11 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/340.cert"

theorem cut341 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/341.cert"

theorem cut342 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/342.cert"

theorem cut343 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/343.cert"

theorem cut344 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/344.cert"

theorem cut345 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/345.cert"

theorem cut346 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/346.cert"

theorem cut347 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/347.cert"

theorem cut348 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/348.cert"

theorem cut349 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/349.cert"

theorem cut350 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/350.cert"

theorem cut351 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/351.cert"

theorem cut352 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/352.cert"

theorem cut353 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/353.cert"

theorem cut354 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/354.cert"

theorem cut355 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/355.cert"

theorem cut356 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/356.cert"

theorem cut357 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/357.cert"

theorem cut358 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/358.cert"

theorem cut359 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/359.cert"

theorem cut360 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/360.cert"

theorem cut361 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/361.cert"

theorem cut362 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/362.cert"

theorem cut363 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/363.cert"

theorem cut364 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/364.cert"

theorem cut365 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → x.q 74=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/365.cert"

theorem cut366 (x : Context) : x.q 32=x.q 14 → x.q 39=x.q 11 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/366.cert"

theorem cut367 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/367.cert"

theorem cut368 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 6 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/368.cert"

theorem cut369 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/369.cert"

theorem cut370 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → x.q 1417=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/370.cert"

theorem cut371 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/371.cert"

theorem cut372 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/372.cert"

theorem cut373 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → x.q 1411=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/373.cert"

theorem cut374 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/374.cert"

theorem cut375 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/375.cert"

theorem cut376 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → x.q 1248=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/376.cert"

theorem cut377 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/377.cert"

theorem cut378 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/378.cert"

theorem cut379 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/379.cert"

theorem cut380 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/380.cert"

theorem cut381 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/381.cert"

theorem cut382 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 1228=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/382.cert"

theorem cut383 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/383.cert"

theorem cut384 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/384.cert"

theorem cut385 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 375=x.q 3 → x.q 378=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/385.cert"

theorem cut386 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/386.cert"

theorem cut387 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/387.cert"

theorem cut388 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → x.q 375=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/388.cert"

theorem cut389 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/389.cert"

theorem cut390 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/390.cert"

theorem cut391 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → x.q 74=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/391.cert"

theorem cut392 (x : Context) : x.q 32=x.q 15 → x.q 39=x.q 11 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/392.cert"

theorem cut393 (x : Context) : x.q 39=x.q 11 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/393.cert"

theorem cut394 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/394.cert"

theorem cut395 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/395.cert"

theorem cut396 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/396.cert"

theorem cut397 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/397.cert"

theorem cut398 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/398.cert"

theorem cut399 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/399.cert"

theorem cut400 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/400.cert"

theorem cut401 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/401.cert"

theorem cut402 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/402.cert"

theorem cut403 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/403.cert"

theorem cut404 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/404.cert"

theorem cut405 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/405.cert"

theorem cut406 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/406.cert"

theorem cut407 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/407.cert"

theorem cut408 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/408.cert"

theorem cut409 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → x.q 74=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/409.cert"

theorem cut410 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/410.cert"

theorem cut411 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/411.cert"

theorem cut412 (x : Context) : x.q 39=x.q 13 → x.q 54=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/412.cert"

theorem cut413 (x : Context) : x.q 39=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/413.cert"

theorem cut414 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/414.cert"

theorem cut415 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 15 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/415.cert"

theorem cut416 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/416.cert"

theorem cut417 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/417.cert"

theorem cut418 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/418.cert"

theorem cut419 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/419.cert"

theorem cut420 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/420.cert"

theorem cut421 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/421.cert"

theorem cut422 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/422.cert"

theorem cut423 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/423.cert"

theorem cut424 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/424.cert"

theorem cut425 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/425.cert"

theorem cut426 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/426.cert"

theorem cut427 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/427.cert"

theorem cut428 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/428.cert"

theorem cut429 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → x.q 74=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/429.cert"

theorem cut430 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/430.cert"

theorem cut431 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/431.cert"

theorem cut432 (x : Context) : x.q 39=x.q 14 → x.q 54=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/432.cert"

theorem cut433 (x : Context) : x.q 39=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/433.cert"

theorem cut434 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 13 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/434.cert"

theorem cut435 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1234=x.q 14 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/435.cert"

theorem cut436 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 8 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/436.cert"

theorem cut437 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/437.cert"

theorem cut438 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → x.q 1242=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/438.cert"

theorem cut439 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → x.q 1236=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/439.cert"

theorem cut440 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → x.q 1227=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/440.cert"

theorem cut441 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → x.q 408=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/441.cert"

theorem cut442 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → x.q 401=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/442.cert"

theorem cut443 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → x.q 378=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/443.cert"

theorem cut444 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 3 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/444.cert"

theorem cut445 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/445.cert"

theorem cut446 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → x.q 375=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/446.cert"

theorem cut447 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 4 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/447.cert"

theorem cut448 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/448.cert"

theorem cut449 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → x.q 74=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/449.cert"

theorem cut450 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 1 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/450.cert"

theorem cut451 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 13 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/451.cert"

theorem cut452 (x : Context) : x.q 39=x.q 15 → x.q 54=x.q 14 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/452.cert"

theorem cut453 (x : Context) : x.q 39=x.q 15 → False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/453.cert"

theorem cut454 (x : Context) : False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkStaged x p a "shards/454.cert"

theorem separated : Cluster sample := by unfold Cluster; decide +kernel

theorem noException : Impossible sample := by
  intro m q co inj surj denial base
  exact cut454 ⟨m,q,co,inj,surj,denial,base⟩

theorem identify {m : Table} {q : Q} (h : Consistent sample m q) :
    Classified m := infer separated noException h
end Infer105
#print axioms Infer105.identify
